import Whitefoot.OwnProofs.OccupiedReleases
import Whitefoot.OwnProofs.OccupiedSlots
import Whitefoot.OwnProofs.Resolution
import Fixtures.OwnershipCases
import Whitefoot.OwnProofs.RowEditShares
import Fixtures.OwnershipAtomic

/-!
# Instances the statements of part L4 did not hold of as first written

Each section builds an accepted program and code that departs from the
lowering of `Lowering.lean` (`Lowered.patch`), or a store the
lowering reaches, in which every hypothesis of one statement of
`Whitefoot/OwnStatements.lean`, as part L4 first wrote it, held at one step
and its conclusion did not. The `#guard`s check the decidable hypotheses and
the failing conclusion: the program is accepted, formed and keeps its
consumed arguments apart, and a comment gives each remaining hypothesis and
why it holds. Each section then checks that the statement as corrected
excludes the instance. Where the correction is a clause of `stepRealizes`,
the instance's step is the first that does not realize its node, and it makes
its node's accesses at places their locations select and its node's control
(`accessesMatch`, `controlMatches`, the two clauses `stepRealizes` first
had), so it is a clause added since that refuses it, on where an access
through a reference variable lands (`accessesHeld`), on what the step
leaves (`stepLeaves`) or on the sources it forms (`rowSources`). The run's
finding identifies the first failing clause (`firstUnrealized`). Where
the correction is to the analysis, the analysis now ends the reference the
instance held valid. Elsewhere a premise the statement now takes is false of
the instance.
`research/investigations/spec-redesign/LEAN-L4.md` names each correction and
the commits at which every instance was checked against the statements as
first written. Other sections check clauses and premises that no statement
as first written needed, but the frame invariant does: the clauses on call
arguments and on what a reference parameter selects, the clause on argument
temporaries (`misfitTailArg`), the premise on what a self transfer passes
(`ownArgThroughTail`), the clauses on the entry targets a call binds and a
self transfer passes (`crossedEntry`, `swappedEntry`), the clause on what a
self transfer passes its parameters (`crossedTransfer`), the clause on the
bindings an event writes with a value (`unformedNodes`), and the premises on
effect rows (`writeThroughCall`, `unlistedWrites`, `passedOnRead`,
`paramUnderParamRead`). One section (`terminatedAfterShare`) reaches its
machine by the host's termination, a step `checkRun` does not take.

The sections of block E (#818) run the transcribed lowering with no patch.
Where a clause of `stepRealizes` refused that faithful lowering (`resliced`),
the section checks that every step now realizes its node. Where another
block's correction already excludes an instance, the section checks every
other premise and that this one is false (`tempRef`), or,
for block D's premise on captured symbols, which came after them, keeps the
instance's own checks and adds that the premise is false of the run
(`recaptured`, `capturedThenOwed`, `staleAlias`).

The valuation of a run is the one `checkRun` keeps: a captured symbol's value
the step that read it gave, a literal its own number.

A new group of instances goes in a new file under `Fixtures/`, imported by
`Fixtures.lean`, not at the end of this one.
-/

namespace OwnCounter

open Kernel OwnFixture

/-- Check the judgment, the nodes' form and the consumed arguments'
apartness in `RealizesProgram`. -/
def judgedPremisesHold (L : Lowered) (cells : TypeCells T := OwnFixture.cells) : Bool :=
  accepted cells L.pr L.prog && programFormed cells L.pr L.prog && programArgsApart cells L.pr L.prog

/-- The conjuncts of `RealizesProgram` that judge the program alone, but the
typing of calls and of self transfers' arguments and the effect rows. -/
def programPremisesHold (L : Lowered) : Bool :=
  judgedPremisesHold L && namesFormed L.prog

/-- The conjuncts of `RealizesProgram` on the effect rows: they cover the
bodies (`rowsCover`), give the calls' written paths (`writesFromRows`) and
are kept apart where written (`refArgsApart`). -/
def rowPremises (L : Lowered) : List (String × Bool) :=
  [("rowsCover", rowsCover cells L.pr L.prog), ("writesFromRows", writesFromRows L.prog),
   ("refArgsApart", refArgsApart cells L.pr L.prog)]

/-- The row premises a program misses. -/
def rowsMissed (L : Lowered) : List String := (rowPremises L).filterMap fun (n, ok) => if ok then none else some n

/-- The conjuncts of `RealizesProgram` that judge the program alone, and the
constants premise of the start's store (`premisesMissed`). -/
def premisesHold (L : Lowered) : Bool := judgedPremisesHold L && (premisesMissed L).isEmpty

/-- The premises `premisesHold` reads but the judgment's acceptance, for a
program the judgment refuses where the concrete check is still to be read. -/
def premisesBesideAcceptance (L : Lowered) : Bool :=
  programFormed cells L.pr L.prog && programArgsApart cells L.pr L.prog && (premisesMissed L).isEmpty

/-- Whether program `L` meets every premise `premisesHold` reads but those of
`missed`, which it misses. -/
def missesOnly (L : Lowered) (missed : List String) : Bool := judgedPremisesHold L && premisesMissed L == missed

/-- The events of program `L` that are not typed (`untypedEventsIn`). -/
def untypedEvents (L : Lowered) : List (Nat × Nat × Nat) := untypedEventsIn cells L

/-- The conjuncts of `RealizesProgram` that judge the program alone, with the
program's form as first written, its nodes formed (`programNodesFormed`), in
place of `programFormed`. -/
def firstPremisesHold (L : Lowered) : Bool :=
  accepted cells L.pr L.prog && programNodesFormed cells L.pr L.prog && programArgsApart cells L.pr L.prog &&
    callsTyped cells L.prog && tailArgsFromParams cells L.pr L.prog && (rowsMissed L).isEmpty

/-- Whether every step a run took, up to its end, realized its node. -/
def realizedThroughout (r : Report) : Bool := (r.of "realizes").isEmpty

/-- Whether every step of a run realizes its node and meets the step
premises of `ReleasedExactlyOnce` (`RowsKeepHandles`, `ExitsWalkTheirType`). -/
def stepPremisesHold (L : Lowered) : Bool :=
  let r := checkRun L
  realizedThroughout r && (r.of "RowsKeepHandles").isEmpty && (r.of "ExitsWalkTheirType").isEmpty

/-- The machine at the first step at point `pt`, and what that step gives. -/
def stepAt (L : Lowered) (pt : Pt) : Option (Machine Pt × Frame Pt × RowResult Pt) :=
  let m := (checkRunUntil L (· == pt)).machine
  match rootFrame m with
  | some (st, f) => if f.point == pt then some (m, f, execRow st.reach (L.rowAt pt f.act) m.store []) else none
  | none => none

/-- The store before access `n` of the root frame's row observed by `stepAt`. -/
def stepStoreBefore (L : Lowered) (m : Machine Pt) (n : Nat) : Option Store := do
  let (st, f) ← rootFrame m
  rowStoreBefore L m st f n

/-- Whether the step at `pt` writes a reference into a root that is not a
binding of the step's own activation. -/
def writesOtherRoot (L : Lowered) (pt : Pt) : Bool :=
  match stepAt L pt with
  | some (_, f, .ok _ evs _) =>
    evs.any fun
      | .refBind (.binding a _) _ _ => a != f.act
      | .refBind .. => true
      | .access .. => false
  | _ => false

/-- The first node at which a run's step does not realize its node. -/
def firstUnrealized (L : Lowered) : Option String := ((checkRun L).of "realizes").head?

/-- Check the old postcondition independently when an access now fails
earlier. These examples use only literal indices. -/
private def leavesAt (L : Lowered) (pt : Pt) : Option Bool := do
  let (m, f, .ok store es ctl) ← stepAt L pt | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr pt.1 pt.2
  return stepLeaves c L.prog Sym.own m.store f.act (stepStoreBefore L m) a node store es ctl

/-- At the first step at `pt`: whether each write leaves the value its
event gives it (`writesMatchSources`), and the
value of each of realization's fit clauses, by name. -/
def writesAndFits (L : Lowered) (pt : Pt) : Option (Bool × List (String × Bool)) := do
  let (m, f, .ok store es ctl) ← stepAt L pt | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr pt.1 pt.2
  return (writesMatchSources (keyWidths Sym.own) c (stepStoreBefore L m) (RowEvent.accesses es) a node.evs ctl,
    [("fitsAfter", fitsAfter c store f.act a node.evs ctl.pendingDest),
     ("pendingFit", pendingFit c store a node.evs ctl.pendingDest),
     ("retFits", retFits c ctl), ("openStateFit", openStateFit c m.store store f.act node ctl)])

/-- Whether, at the first step at `pt`, every write is its source's value and
the fit clause `name` fails: a step only that clause refuses, beside the
values the writes are checked to be. -/
def fitAloneRefuses (L : Lowered) (pt : Pt) (name : String) : Bool :=
  match writesAndFits L pt with
  | some (true, fits) => fits.lookup name == some false
  | _ => false

/-- The reached nodes, as points, whose events `nodeFormed` refuses in the
state the analysis gives on entry to them. -/
def unformedNodes (L : Lowered) : List Pt :=
  (List.range L.prog.length).flatMap fun fn =>
    match L.prog[fn]? with
    | none => []
    | some b =>
      let an := analyzeBody cells (L.pr fn) b
      (List.range b.nodes.length).filterMap fun j =>
        match (an.pass.ins[j]?).bind id, b.nodes[j]? with
        | some st, some node => if nodeFormed (ctxAt cells (L.pr fn) b j) st node.evs then none else some (fn, j)
        | _, _ => none

/-! ## A reference to a place its formation did not select

`ValidReferenceExists`, `StaticValidityIsRefValid` and
`ResolveAgreesWithConcretize`. The formation `r = &x` writes a reference to
`y.5`, a part `y` does not have. The step makes the formation's one access, the
write of `r`, so it realizes its node. At the next node `r` is valid by the
static judgment and selects no existing place, and its run-time resolution
`y.5` is no place its static location `x` selects; after `y` is consumed, `r`
is not valid by the trace while the static judgment still holds it valid.
The reference clause (`refBindsMatch`) refuses the formation: the location
`x` that `r` is bound to selects `x`, not `y.5`. -/

/-- `x` and `y` boxes, `r = &x`, `r2 = &r^`, then `z = move y`. -/
def wrongRef : Lowered :=
  { prog := [{
      locals := [("x", "Box<u64>", .own), ("y", "Box<u64>", .own), ("z", "Box<u64>", .own),
        ("r", "Box<u64>", .ref), ("r2", "Box<u64>", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
        nd [.init "y" (.leaf (lit (boxed (u 2))))] [2],
        nd [.formRef "r" (B "x")] [3],
        nd [.formRef "r2" (via "r")] [4],
        nd [.init "z" (.leaf (mv (B "y")))] [5],
        nd [.scopeExit [["x", "y", "z", "r", "r2"]]] [6],
        nd [retStatus 0] []] }],
    patch := [((0, 2), patchRow (fun p v =>
      match p.root, v with
      | .binding act _, .ref _ _ => .ref ⟨.binding act "y", [5]⟩
      | _, v => v) id)] }

/-- Whether, at the step at `pt`, the written place `p` resolves at run time
(`resolvePlace`) to a machine place that none of its static locations selects. -/
def resolvesOutside (L : Lowered) (pt : Pt) (p : RPlace T) : Bool :=
  match stepAt L pt, L.prog[pt.1]? with
  | some (m, f, _), some b =>
    match ((analyzeBody cells (L.pr pt.1) b).pass.ins[pt.2]?).bind id,
        resolvePlace cells b (valOf [] f.act) m.store f.act p with
    | some a, some sel =>
      sel.places.any fun q => !(resolve a p).any fun l => concretizesB cells (valOf [] f.act) m.store f.act l q
    | _, _ => false
  | _, _ => false

#guard premisesHold wrongRef
#guard firstUnrealized wrongRef == some "function 0 node 2: what it leaves"
#guard !((checkRun wrongRef).of "ValidReferenceExists").isEmpty
#guard !((checkRun wrongRef).of "StaticValidityIsRefValid").isEmpty
#guard resolvesOutside wrongRef (0, 3) (via "r")

/-! ## A range reference with fewer elements than `hi - lo`

`RangeLenIsDifference`. The formation `view = &values[0..2]` writes a range
of one element; its accesses are the formation's. The reference clause
refuses it: the location `values[0..2]` selects two elements. -/

/-- `view = &values[0..2]` over an array of two. -/
def shortRange : Lowered :=
  { prog := [{
      locals := [("values", "Array<u8>", .own), ("view", "Range<u8>", .ref)],
      nodes := [
        nd [.init "values" (.leaf (lit (full [.int 8 false 0, .int 8 false 0])))] [1],
        nd [.formRange "view" (B "values") 0 2] [2],
        nd [.scopeExit [["values", "view"]]] [3],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 2), (0, .leLen 2 (B "values"))],
    patch := [((0, 1), patchRow (fun _ v =>
      match v with
      | .range b es _ => .range b (es.take 1)
      | v => v) id)] }

/-- The number of elements the range reference `r` holds after the step at
`pt`. -/
def rangeLenAfter (L : Lowered) (pt : Pt) (r : String) : Option Nat :=
  match stepAt L pt with
  | some (_, f, .ok store _ _) =>
    match store.root? (.binding f.act r) with
    | some (.range _ es _) => some es.length
    | _ => none
  | _ => none

#guard premisesHold shortRange
#guard firstUnrealized shortRange == some "function 0 node 1: what it leaves"
#guard rangeLenAfter shortRange (0, 1) "view" == some 1

/-! ## A formation that writes a value in place of its reference

`RangeLenIsDifference`, and `FramesAgree` through `RowEventsAgree`. The
formation `view = &values[0..2]` writes the value `0` into `view` in place of
the range. Its access is the formation's write of `view`, but a value
write records no reference (`RowEvent.ofWrite`). The formation lacks
both its binding record (`refBindsMatch`) and a range in the final store
(`boundRefsHeld`). Its step is the first that does not realize its node. -/

/-- `shortRange`'s formation writing a `u64` into `view`. -/
def rangeAsValue : Lowered :=
  { shortRange with
    patch := [((0, 1), patchRow (fun _ v =>
      match v with
      | .range _ _ _ => .owned (u 0)
      | v => v) id)] }

#guard premisesHold rangeAsValue
#guard firstUnrealized rangeAsValue == some "function 0 node 1: what it leaves"
#guard rangeLenAfter rangeAsValue (0, 1) "view" == none
#guard ((checkRun rangeAsValue).of "FrameAgrees").head? == some "function 0 node 2"

/-! ## A range formed through a loop head's cover

`RangeLenIsDifference`, and `FramesAgree` through `RowEventsAgree`, with
`ValidReferenceExists`. `cur = &values[0..4]` before a loop whose body forms
`view = &cur^[0..1]` and then rebinds `cur = &cur^[1..3]`, which selects
`values[1..3]`. The two shapes of `cur` that reach the loop's head, with the
head's identities `ι0`, `ι1` in place of their captured offsets [REF-1], share
the root `values` and the step `[ι0..ι1]`, so the head's description of `cur`
is the cover `values[ι0..ι1].**`, and `view`'s one location is that cover
extended by the range step. The first round of the summaries asks REF-4's
bound of the re-slice of the head's path `values[ι0..ι1]`, which the facts
state over the identities (`headRange`). The step at the formation
writes a range of no element, or, in `rangeOutsideCover`, a range of a place
under `values` that does not exist. A cover's location selects every place
under its anchor and no length (`locHolds`), so the step realized its node,
as did every other step of the run: `view` held no element where `hi - lo` is
1, and in `rangeOutsideCover` the frame did not agree at the next node. The
facts the derivation lists hold at the nodes that read them, the three
formations. A reference variable a formation binds now holds exactly what the
run-time resolution of the formed place selects (`boundRefsHeld`,
`resolveFormation`), so the formation's step is the first that does not realize
its node. -/

/-- The range step `[ι0..ι1]` over a base of type `ty` that loop head `h`
gives reference variable `g` as the first step of a path from root `r`: its
two ends are the head's identities (`StepR.atHeader`) [REF-1]. -/
def headRange (h : Nat) (g : String) (r : SRoot) (ty : T) : StepR T :=
  .range ty (.header h g r [.range] 0) (.header h g r [.range] 1)

/-- `cur = &values[0..4]`, then a loop that forms `view = &cur^[0..1]` and
rebinds `cur = &cur^[1..3]`; the formation of `view` writes a range of no
element. -/
def rangeThroughCover : Lowered :=
  { prog := [{
      locals := [("values", "Array<u8>", .own), ("more", "bool", .own), ("cur", "Range<u8>", .ref),
        ("view", "Range<u8>", .ref)],
      nodes := [
        nd [.init "values" (.leaf (lit (full [.int 8 false 0, .int 8 false 0, .int 8 false 0,
          .int 8 false 0])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRange "cur" (B "values") 0 4] [3],
        nd [.branch (B "more")] [4, 7],
        nd [.formRange "view" (via "cur") 0 1] [5],
        nd [.formRange "cur" (via "cur") 1 3] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["values", "more", "cur", "view"]]] [8],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 4), (0, .leLen 4 (B "values")), (0, .le 0 1), (0, .leLen 1 (via "cur")),
      (0, .le 1 3), (0, .leLen 3 (via "cur")),
      (0, .leLen 3 ⟨.binding "values", [headRange 3 "cur" (.binding "values") "Array<u8>"]⟩)],
    patch := [((0, 4), patchRow (fun _ v =>
      match v with
      | .range b _ _ => .range b []
      | v => v) id)] }

/-- Whether the analysis's state on entry to node `j` of function `fn`
describes reference variable `x` by a cover alone. -/
def coveredAt (L : Lowered) (fn j : Nat) (x : String) (cells : TypeCells T := OwnFixture.cells) : Bool :=
  match L.prog[fn]? with
  | some b =>
    match ((analyzeBody cells (L.pr fn) b).pass.ins[j]?).bind id with
    | some a =>
      match a.holders.find? (·.name == x) with
      | some h => !h.targets.isEmpty && h.targets.all fun | .cover .. => true | .path _ => false
      | none => false
    | none => false
  | none => false

#guard premisesHold rangeThroughCover
#guard coveredAt rangeThroughCover 0 4 "cur"
#guard firstUnrealized rangeThroughCover == some "function 0 node 4: what it leaves"
#guard rangeLenAfter rangeThroughCover (0, 4) "view" == some 0

/-- `rangeThroughCover`'s formation writing a range of one place under
`values` that does not exist, its slot 7 of four. -/
def rangeOutsideCover : Lowered :=
  { rangeThroughCover with
    patch := [((0, 4), patchRow (fun _ v =>
      match v with
      | .range b _ _ => .range b [b.below [Layout.slots, 7]]
      | v => v) id)] }

#guard premisesHold rangeOutsideCover
#eval expectEq "rangeOutsideCover's first unrealized step" (firstUnrealized rangeOutsideCover)
  (some "function 0 node 4: what it leaves")
#eval expectEq "rangeOutsideCover's first frame that does not agree"
  ((checkRun rangeOutsideCover).of "FrameAgrees").head? (some "function 0 node 5")

/-! ## A reference that leaves its function

`NoReferenceInValues`. The callee's assignment through its reference
parameter writes, in place of the value, a reference to the callee's own
parameter into the caller's binding `x`; the caller copies `x` into `y` and
returns `y`. The callee's step makes the assignment's accesses at the places
its locations select, and the return's value was not judged, so every step
realized its node, and at the commit `LEAN-L4.md` names the execution ended
with a reference. The statement now says that every reference a realized
step writes is in a root of the step's own activation, which the callee's
step breaks, and the reference clause refuses that step. A return now
carries a value (`Control.ret`), so the caller's return of the reference it
copied is no row the code can have, and the run is stuck at that return.

A second instance, a row that returned a reference to its binding `x` in
place of its status, was checked at the commit `LEAN-L4.md` names. A return
now carries a value (`Control.ret`), so no row can be written that returns a
reference, and the instance is gone with the type. -/

/-- `main` passes `&x` to a callee that sets `r^ = 7`, then returns a copy of
`x`. -/
def escapeThroughParam : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.call 1 [.ref (B "x")] [B "x"] none false] [2],
        nd [.init "y" (.leaf (bare (B "x")))] [3],
        nd [.ret (some (.leaf (bare (B "y")))) none] []] },
    { params := [("r", "u64", .ref)], row := [rowWrites "r"],
      nodes := [
        nd [.assign (via "r") (.leaf (lit (u 7))), .scopeExit []] [1],
        nd [retUnit] []] }],
    patch := [((1, 0), patchRow (fun p v =>
      if p == Place.binding ([], 0) "x" then .ref (Place.binding ([], 1) "r") else v) id)] }

#guard premisesHold escapeThroughParam
#guard firstUnrealized escapeThroughParam == some "function 1 node 0: what it writes"
#guard writesOtherRoot escapeThroughParam (1, 0)
#guard (checkRun escapeThroughParam).stuck escapeThroughParam
#guard ((rootFrame (checkRun escapeThroughParam).machine).map (·.2.point)) == some (0, 3)

/-! ## An entry that takes a parameter

`ConsumedNotReused`. This code says its entry receives nothing
(`Code.entryStart`), so the entry's own parameter, live by the judgment on
entry, holds no value; the read of it is not defined, which every step
realizes. `RealizesProgram` asks that the start give each parameter its
argument (`EntryRealized`); `EntryArguments.lean` runs entries that receive
theirs. -/

/-- `main(x: u64)` reads `x`. -/
def entryParam : Lowered :=
  { prog := [{
      params := [("x", "u64", .own)], locals := [("y", "u64", .own)],
      nodes := [
        nd [.init "y" (.leaf (bare (B "x")))] [1],
        nd [retStatus 0] []] }] }

#guard premisesHold entryParam
#guard realizedThroughout (checkRun entryParam)
#guard !((checkRun entryParam).of "ConsumedNotReused").isEmpty
#guard !entryHasNoParameter entryParam.prog

/-! ## Owned values of another shape than their type's

`ValidReferenceExists`: the initialization of the struct `x` writes `()`, so
`r = &x.0`, which writes the reference its formation selects, names no
existing place. `ReleaseFixedPerEdge`: the initialization of `o: Outer`
writes a struct of one part, so the move out of `o.0` leaves `o` with no part
`1`, which the step's scope exit then releases. `NoHoleObserved`: the
initialization of a window writes a slot below its `len` holding no value, or
a `len` past its capacity, which [WIN-1]'s shape as `windowShaped` reads it
admitted. Every write is at the place its node writes. The fit clause
(`fitsAfter`) refuses each initialization, whose value is not of its type's
shape (`fitsTy`); `windowShaped` now bounds `len` by the capacity. -/

/-- `x: Pair` initialized, then `r = &x.0`. -/
def unitStruct : Lowered :=
  { prog := [{
      locals := [("x", "Pair", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.formRef "r" (at_ "x" [.field 0])] [2],
        nd [.scopeExit [["x", "r"]]] [3],
        nd [retStatus 0] []] }],
    patch := [((0, 0), patchRow (fun _ v =>
      match v with
      | .owned _ => .owned .unit
      | v => v) id)] }

#guard premisesHold unitStruct
#guard ((checkRun unitStruct).of "FrameAgrees").head? == some "function 0 node 1"
#guard firstUnrealized unitStruct == some "function 0 node 0: what it writes"
#guard !((checkRun unitStruct).of "ValidReferenceExists").isEmpty

/-- `o: Outer` initialized, then `i = move o.0`, which releases `o.1` and
`o`. -/
def missingField : Lowered :=
  { prog := [{
      locals := [("o", "Outer", .own), ("i", "Inner", .own)],
      nodes := [
        nd [.init "o" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.init "i" (.leaf (mv (at_ "o" [.field 0]))), .scopeExit []] [2],
        nd [.scopeExit [["o", "i"]]] [3],
        nd [retStatus 0] []] }],
    patch := [((0, 0), patchRow (fun _ v =>
      match v with
      | .owned _ => .owned (strct [strct [u 1]])
      | v => v) id)] }

/-- Whether the step at `pt` ends with a scope exit that releases a place
holding no value. -/
def releasesEmptyPlace (L : Lowered) (pt : Pt) : Bool :=
  match stepAt L pt with
  | some (_, _, .ok store _ (.scopeExit _ rel _)) => rel.any fun (q, _) => !store.holds q
  | _ => false

#guard premisesHold missingField
#guard firstUnrealized missingField == some "function 0 node 0: what it writes"
#guard releasesEmptyPlace missingField (0, 1)

/-- `s` initialized, then `x = s[i]` with `i < s.len` stated. -/
def windowRead (slots : Owned) (i : Nat) : Lowered :=
  { prog := [{
      locals := [("s", "Slots<u64>", .own), ("x", "u64", .own)],
      nodes := [
        nd [.init "s" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.init "x" (.leaf (bare (at_ "s" [.index "Slots<u64>" i])))] [2],
        nd [.scopeExit [["s", "x"]]] [3],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen i (B "s"))],
    patch := [((0, 0), patchRow (fun _ v =>
      match v with
      | .owned _ => .owned slots
      | v => v) id)] }

/-- A window of `len` 2 whose slot 1 holds no value. -/
def holeBelowLen : Owned := storage 2 2 0 [some (u 1), none]

/-- A window of `len` 5 and capacity 2. -/
def lenPastCap : Owned := storage 5 2 0 [some (u 1), some (u 2)]

#guard premisesHold (windowRead holeBelowLen 1)
#guard firstUnrealized (windowRead holeBelowLen 1) == some "function 0 node 0: what it writes"
#guard !((checkRun (windowRead holeBelowLen 1)).of "NoHoleObserved").isEmpty
#guard !windowShaped cells "Slots<u64>" lenPastCap
#guard premisesHold (windowRead lenPastCap 3)
#guard firstUnrealized (windowRead lenPastCap 3) == some "function 0 node 0: what it writes"
#guard !((checkRun (windowRead lenPastCap 3)).of "NoHoleObserved").isEmpty

/-! ## Two subscripts of a ring proved apart that select one slot

`OverlapSound`. The judgment separates `w[i]` from `w[k]`, and `w[a..b]`
from `w[c..d]`, by facts that hold in the store; the ring's slot map is
`(head + i) mod cap`, so offsets `0` and `cap` select one slot. The statement
quantifies over every pair of resolved places, so no step needs to access
them; the run reaches the frame with every step realized, under any
valuation, since no node's location captures a symbol. The last instance
proves both offsets below `len`, which is past the capacity. The statement
now speaks of places whose subscripts and ranges are within `len` in the
store, under the run's values of their symbols (`boundsHold`), through storage
of window shape (`shapedAlong`), whose `len` is at most the capacity: the
first two instances each have an offset or a range end past `len`, and the
third's ring has no window shape. Two offsets below the `len` of a ring of
window shape select two slots. -/

/-- A ring `w` initialized to `slots`, then bindings holding the captured
symbols' values, at node 1 on. -/
def ringFrame (slots : Owned) (facts : List (Query T)) : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("a", "u64", .own), ("b", "u64", .own), ("c", "u64", .own),
        ("d", "u64", .own)],
      syms := [(100, "a"), (101, "b"), (102, "c"), (103, "d")],
      nodes := [
        nd [.init "w" (.leaf (lit slots))] [1],
        nd [.init "a" (.leaf (lit (u 0))), .init "b" (.leaf (lit (u 1))), .init "c" (.leaf (lit (u 2))),
          .init "d" (.leaf (lit (u 3)))] [2],
        nd [.scopeExit [["w", "a", "b", "c", "d"]]] [3],
        nd [retStatus 0] []] }],
    facts := facts.map ((0, ·)) }

/-- The values of the captured symbols at node 2. -/
def ringVal (s : Sym) : Nat :=
  if s == 100 then 0 else if s == 101 then 1 else if s == 102 then 2 else if s == 103 then 3 else s.own

/-- Check every answer the derivation gives at this point in the run. -/
private def answersHold (L : Lowered) (f : Frame Pt) (val : Valuation) (store : Store) : Bool :=
  (L.facts.all fun (fn, q) => fn != f.point.1 || q.holds cells val store f.act) &&
    L.nodeFacts.all fun (pt, q) => pt != f.point || q.holds cells val store f.act

/-- Whether, at the frame at node 2, the judgment says `p` and `q` are
disjoint, every fact the derivation states holds, and some machine place `p`
selects overlaps one `q` selects. -/
def overlapAtFrame (L : Lowered) (p q : RPlace T) : Bool :=
  match stepAt L (0, 2) with
  | some (m, f, _) =>
    judge cells (L.pr 0 2) p q == .disjoint &&
      answersHold L f ringVal m.store &&
      (selPlaces cells ringVal m.store f.act p).any fun a =>
        (selPlaces cells ringVal m.store f.act q).any fun b => a.overlaps b
  | none => false

/-- Whether, at the frame at node 2, the places `p` and `q` meet the premises
`OverlapSound` now takes of them (`boundsHold`, `shapedAlong`). -/
def overlapPremisesAt (L : Lowered) (p q : RPlace T) : Bool :=
  match stepAt L (0, 2) with
  | some (m, f, _) =>
    boundsHold cells ringVal m.store f.act p && boundsHold cells ringVal m.store f.act q &&
      shapedAlong cells ringVal m.store f.act p && shapedAlong cells ringVal m.store f.act q
  | none => false

/-- Whether, at the frame at node 2, the subscripts and ranges of `p` are
within their bases' `len` (`boundsHold`). -/
def boundedAtFrame (L : Lowered) (p : RPlace T) : Bool :=
  match stepAt L (0, 2) with
  | some (m, f, _) => boundsHold cells ringVal m.store f.act p
  | none => false

/-- The ring's subscript at a symbol. -/
def ringAt (i : Sym) : RPlace T := at_ "w" [.index "Ring<u64>" i]

/-- The ring's range between two symbols. -/
def ringRange (lo hi : Sym) : RPlace T := at_ "w" [.range "Ring<u64>" lo hi]

/-- A ring of two filled slots. -/
def ringTwo : Owned := storage 2 2 0 [some (u 1), some (u 2)]

#guard premisesHold (ringFrame ringTwo [.ne 100 102])
#guard realizedThroughout (checkRunUntil (ringFrame ringTwo [.ne 100 102]) (· == (0, 2)))
#guard overlapAtFrame (ringFrame ringTwo [.ne 100 102]) (ringAt 100) (ringAt 102)
#guard premisesHold (ringFrame ringTwo [.le 101 102])
#guard overlapAtFrame (ringFrame ringTwo [.le 101 102]) (ringRange 100 101) (ringRange 102 103)
-- The third instance's initialization writes a ring of no `Ring<u64>` shape,
-- the one event typing refuses (`srcTyped`) and the one premise it misses;
-- `ringTwo`'s instances are its typed twins.
#guard missesOnly (ringFrame lenPastCap [.ne 100 102, .ltLen 100 (B "w"), .ltLen 102 (B "w")]) ["callsTyped"]
#guard untypedEvents (ringFrame lenPastCap [.ne 100 102, .ltLen 100 (B "w"), .ltLen 102 (B "w")]) == [(0, 0, 0)]
#guard overlapAtFrame (ringFrame lenPastCap [.ne 100 102, .ltLen 100 (B "w"), .ltLen 102 (B "w")])
  (ringAt 100) (ringAt 102)
#guard !overlapPremisesAt (ringFrame ringTwo [.ne 100 102]) (ringAt 100) (ringAt 102)
#guard !overlapPremisesAt (ringFrame ringTwo [.le 101 102]) (ringRange 100 101) (ringRange 102 103)
#guard boundedAtFrame (ringFrame lenPastCap [.ne 100 102, .ltLen 100 (B "w"), .ltLen 102 (B "w")])
  (ringAt 100)
#guard !overlapPremisesAt (ringFrame lenPastCap [.ne 100 102, .ltLen 100 (B "w"), .ltLen 102 (B "w")])
  (ringAt 100) (ringAt 102)
#guard overlapPremisesAt (ringFrame ringTwo [.ne 100 101, .ltLen 100 (B "w"), .ltLen 101 (B "w")])
  (ringAt 100) (ringAt 101)
#guard judge cells ((ringFrame ringTwo [.ne 100 101, .ltLen 100 (B "w"), .ltLen 101 (B "w")]).pr 0 2)
  (ringAt 100) (ringAt 101) == .disjoint
#guard !overlapAtFrame (ringFrame ringTwo [.ne 100 101, .ltLen 100 (B "w"), .ltLen 101 (B "w")])
  (ringAt 100) (ringAt 101)

/-! ## A subscript whose step names another type than its storage's

`NoHoleObserved`. The ring `w` has capacity 2, `head` 1 and `len` 1, so its
one element is at slot 1 and slot 0 is free, the shape of [WIN-1] for
`Ring<u64>`. At node 2 the derivation proves `a < w.len` with `a` 0, which
holds in the store. The statement quantifies over the type an index step
names, and `w[a]` stepped as a `Slots<u64>` subscript selects slot `a`, slot 0,
by the identity slot map, where the ring's own map `(head + i) mod cap` selects
slot 1. This fixture's derivation proves its facts at every node of the
function (`Lowered.pr`); the instance's derivation proves `a < w.len` at node 2
only, where it holds and where every step before realized its node, and no
judgment of the program reads the fact, so the program is accepted under
either. The statement now speaks of the subscripts a node's first event names
whose steps name their storage's type (`stepsTyped`), which `w[a]` stepped as
a `Slots<u64>` subscript does not, and `ringAt 100` and a subscript below a
range step, which selects among the range's elements by offset alone, do. -/

/-- A ring of capacity 2 whose one element is at slot 1. -/
def ringHeadOne : Owned := storage 1 2 1 [none, some (u 1)]

/-- Whether, at the frame at node 2, every fact the derivation states holds,
and some machine place `p` selects holds no value. -/
def holeAtFrame (L : Lowered) (p : RPlace T) : Bool :=
  match stepAt L (0, 2) with
  | some (m, f, _) =>
    answersHold L f ringVal m.store &&
      (selPlaces cells ringVal m.store f.act p).any fun q => !m.store.holds q
  | none => false

#guard premisesHold (ringFrame ringHeadOne [.ltLen 100 (B "w")])
#guard realizedThroughout (checkRunUntil (ringFrame ringHeadOne [.ltLen 100 (B "w")]) (· == (0, 2)))
#guard holeAtFrame (ringFrame ringHeadOne [.ltLen 100 (B "w")]) (at_ "w" [.index "Slots<u64>" 100])
#guard !holeAtFrame (ringFrame ringHeadOne [.ltLen 100 (B "w")]) (ringAt 100)

/-- Whether a place's steps name their storage's types in the first function
of a program (`stepsTyped`). -/
def typedIn (L : Lowered) (p : RPlace T) : Bool :=
  match L.prog[0]? with
  | some b => stepsTyped cells b p
  | none => false

#guard !typedIn (ringFrame ringHeadOne []) (at_ "w" [.index "Slots<u64>" 100])
#guard typedIn (ringFrame ringHeadOne []) (ringAt 100)
#guard typedIn (ringFrame ringHeadOne []) (at_ "w" [.range "Ring<u64>" 100 101, .index "Slots<u64>" 100])

/-! ## A creation's walk that is the derived walk at one value only

`ReleaseWalkOrder`, its first conjunct. The creation of the shared object
holding the ring carries a walk equal to the derived walk of `Ring<Shared>`
at the value it creates, and empty at every value whose `len` is not 2, so
the creation realizes its node. A value of the same shape with `len` 1 holds
handles the derived walk of every type ends or none of them; the walk the
machine keeps ends none of them while the derived walk of the object's type
ends one, and a derived walk visits by the value's shape, so no type's
derived walk is the kept one. `RealizesProgram` now takes every creation to
carry, as a function, the derived walk of the type its node's sharing names
(`CreationsWalkTheirType`), here `Ring<Shared>`, which the kept walk is not:
the two differ at `ringOne`. The lowering with no row patched meets the
premise (`lowering_creationsWalkTheirType`, `LoweringWalks.lean`). -/

/-- The walk `w` at a value whose `len` word is 2, and no handle elsewhere. -/
def lenTwoOnly (w : Owned → List ObjId) (x : Owned) : List ObjId :=
  match x with
  | .agg _ _ (.full (.int _ _ n) _) => if n == 2 then w x else []
  | _ => []

/-- The ring's sharing, its creation carrying `lenTwoOnly` of its walk. -/
def narrowWalk : Lowered :=
  { (ringRelease true).low with
    patch := [((0, 4), patchRow (fun _ v => v) fun c =>
      match c with
      | .create k w v d n => .create k (lenTwoOnly w) v d n
      | c => c)] }

/-- A ring state of `len` 1 holding two handles. -/
def ringOne : Owned :=
  .agg false 0 (Parts.ofList [some (u 1), some (u 2), some (u 1),
    some (strct [.handle ([], 0), .handle ([], 1)])])

/-- The walk the machine keeps for the shared object that holds the ring, the
last one created, after its creation. -/
def keptWalk : Option (Owned → List ObjId) :=
  ((checkRunUntil narrowWalk (· == (0, 5))).machine.walks.getLast?).map (·.2)

#guard premisesHold narrowWalk
#guard realizedThroughout (checkRun narrowWalk)
#guard (keptWalk.map fun w => (w ringOne).isEmpty) == some true
#guard (releaseWalk cells "Ring<Shared>" ringOne).length == 1
#guard (keptWalk.map fun w => w ringOne != releaseWalk cells "Ring<Shared>" ringOne) == some true

/-! ## A frame of a run that has ended

`ConsumedNotReused`. The entry returns `move t`, which consumes `t`. The
return of the root context's last activation ends the execution and leaves
the strand as it was, its frame at the return's node, where the judgment
holds `t` live on entry. At the machine the run ends with, the frame's row,
which would consume `t` again, is not defined, so the step realizes its node,
and `t` holds no value. A running frame is now one of an execution that has
not ended (`RunningFrame`), which this machine's has. -/

/-- `main` initializes `t: Token` and returns `move t`. -/
def returnsMoved : Lowered :=
  { prog := [{
      locals := [("t", "Token", .own)],
      nodes := [
        nd [.init "t" (.agg false 0 [lit (u 7)])] [1],
        nd [.ret (some (.leaf (mv (B "t")))) none] []] }] }

/-- At the machine the run ends with, whether its root frame is at `pt`,
about to take a row step that realizes its node, where the judgment holds
`x` live on entry and the store holds no value at `x`. -/
def liveButEmptyAtEnd (L : Lowered) (pt : Pt) (x : String) : Bool :=
  let m := (checkRun L).machine
  match rootFrame m, L.prog[pt.1]? with
  | some (st, f), some b =>
    f.point == pt && st.pending.isEmpty &&
      (match st.mode with
       | .run => true
       | _ => false) &&
      stepRealizes cells (valOf [] f.act) L.prog { node := fun p => some p } L.pr pt.1 pt.2 m.store f.act
        (rowStoreBefore L m st f) st.frames (execRow st.reach (L.rowAt pt f.act) m.store []) &&
      (match ((analyzeBody cells (L.pr pt.1) b).pass.ins[pt.2]?).bind id with
       | some a => a.live.contains x
       | none => false) &&
      !m.store.holds (Place.binding f.act x)
  | _, _ => false

#guard premisesHold returnsMoved
#guard realizedThroughout (checkRun returnsMoved)
#guard (checkRun returnsMoved).exit == some 7
#guard liveButEmptyAtEnd returnsMoved (0, 1) "t"
#guard (checkRun returnsMoved).machine.ended.isSome

/-! ## The clauses on call arguments and on what a reference parameter selects

The program of `escapeThroughParam`, with code that departs from the
lowering elsewhere. In `wrongArg` the call passes a reference to `y` where its
argument `&x` selects `x`; the step makes the call's accesses and control,
whose argument names are the callee's parameters, and the clause on call
arguments (`callArgsMatch`) refuses it. In `misfitThroughParam` the callee
writes, through its reference parameter, a struct into the caller's `u64`
binding `x`; the step makes the assignment's accesses, writes no reference
and passes no argument, and the clause that the place a reference parameter
selects holds a value of the parameter's referent type (`fitsAfter`) refuses
it. -/

/-- The call of `escapeThroughParam` passing a reference to `y` for `&x`. -/
def wrongArg : Lowered :=
  { escapeThroughParam with
    patch := [((0, 1), patchRow (fun _ v => v) fun c =>
      match c with
      | .call e args d r =>
        .call e (args.map fun (n, h) =>
          match h with
          | .ref ⟨.binding a _, _⟩ _ => (n, .ref (Place.binding a "y"))
          | h => (n, h)) d r
      | c => c)] }

/-- The callee of `escapeThroughParam` writing a struct through `r`. -/
def misfitThroughParam : Lowered :=
  { escapeThroughParam with
    patch := [((1, 0), patchRow (fun p v =>
      if p == Place.binding ([], 0) "x" then .owned (strct [u 1]) else v) id)] }

#guard premisesHold wrongArg
#guard firstUnrealized wrongArg == some "function 0 node 1: what it leaves"
#guard premisesHold misfitThroughParam
#guard firstUnrealized misfitThroughParam == some "function 1 node 0: what it writes"

/-! ## A return with no value where its node returns one

`ConsumedNotReused`. The callee's node returns a `Token`; its row returns no
value. On a machine whose return of no value leaves the caller's destination
empty, the caller's destination `t` is then live on entry to the node after
the call and holds no value, and the consumption of it there is not defined,
which realizes that node. A return now carries a value exactly where its node
returns one (`controlMatches`), so the callee's step does not make its node's
control. The machine also hands back one value for each of the caller's
destinations and does not define a return of fewer [FN-1] (`whyResults`), so
this run stops at the callee's return and never reads `t`. -/

/-- `t = make()`, then `return move t`, where `make`'s row returns nothing. -/
def retNone : Lowered :=
  { prog := [{
      locals := [("t", "Token", .own)],
      nodes := [
        nd [.call 1 [] [] (some "t") false] [1],
        nd [.ret (some (.leaf (mv (B "t")))) none] []] },
    { result := some "Token", nodes := [nd [.ret (some (.agg false 0 [lit (u 7)])) none] []] }],
    patch := [((1, 0), patchRow (fun _ v => v) fun c =>
      match c with
      | .ret _ => .ret []
      | c => c)] }

#guard premisesHold retNone
#eval expectEq "retNone's first unrealized step" (firstUnrealized retNone) (some "function 1 node 0")
#guard (match stepStrand retNone {} (checkRun retNone).machine [] with
        | .stop (.stuck why) => why == whyResults
        | _ => false)

/-- The program of `retNone`, the callee's row returning a `u64` where its
result type is `Token`: the return carries a value, as its node's does, and the
clause on the returned value's type (`retFits`) refuses it. -/
def retMisfit : Lowered :=
  { retNone with
    patch := [((1, 0), patchRow (fun _ v => v) fun c =>
      match c with
      | .ret _ => .ret [u 7]
      | c => c)] }

#guard premisesHold retMisfit
#eval expectEq "retMisfit's first unrealized step" (firstUnrealized retMisfit)
  (some "function 1 node 0: what it leaves")
#guard fitAloneRefuses retMisfit (1, 0) "retFits"

/-- `x` and `y` exchanged, then `x = seven()` over the live word `x`, the
exchange's row writing `x` a record of no parts. The exchange owes `x` the
value it read at `y` (`evWrites`), so `writesMatchSources` refuses the step;
the clause on a pending destination's shape (`pendingFit`) refuses it too,
and is the only fit clause that does, `fitsAfter` exempting the
destination. -/
def pendingMisfit : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .init "y" (.leaf (lit (u 2)))] [1],
        nd [.swap (B "x") (B "y"), .call 1 [] [] (some "x") false] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] },
    { result := some "u64", nodes := [nd [.ret (some (.leaf (lit (u 7)))) none] []] }],
    patch := [((0, 1), patchRow (fun p v =>
      match p with
      | ⟨.binding _ "x", []⟩ => .owned (strct [])
      | _ => v) id)] }

#guard premisesHold pendingMisfit
#eval expectEq "pendingMisfit's first unrealized step" (firstUnrealized pendingMisfit)
  (some "function 0 node 1: what it writes")
#guard writesAndFits pendingMisfit (0, 1) ==
  some (false, [("fitsAfter", true), ("pendingFit", false), ("retFits", true), ("openStateFit", true)])
#guard realizedThroughout (checkRun { pendingMisfit with patch := [] })

/-! ## An owned argument of another shape than its parameter's type

`NoHoleObserved`. The call passes a window whose slot 1 holds no value below
its `len` for the parameter `w`; the callee reads `w[1]`, with `1 < w.len`
stated, and the read is not defined, which realizes the node. An owned
argument is now of its parameter's type's shape (`callArgsMatch`), which the
call's step does not leave. -/

/-- `y = first(move s)`, where `first(w: Slots<u64>)` reads `w[1]`. -/
def holeArg : Lowered :=
  { prog := [{
      locals := [("s", "Slots<u64>", .own), ("y", "u64", .own)],
      nodes := [
        nd [.init "s" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.own (mv (B "s"))] [] (some "y") false] [2],
        nd [.scopeExit [["s", "y"]]] [3],
        nd [retStatus 0] []] },
    { params := [("w", "Slots<u64>", .own)], locals := [("x", "u64", .own)], result := some "u64",
      nodes := [
        nd [.init "x" (.leaf (bare (at_ "w" [.index "Slots<u64>" 1])))] [1],
        nd [.scopeExit [["w"]]] [2],
        nd [.ret (some (.leaf (bare (B "x")))) none] []] }],
    facts := [(1, .ltLen 1 (B "w"))],
    patch := [((0, 1), patchRow (fun _ v => v) fun c =>
      match c with
      | .call e args d r => .call e (args.map fun (n, _) => (n, .owned holeBelowLen)) d r
      | c => c)] }

#guard premisesHold holeArg
#eval expectEq "holeArg's first unrealized step" (firstUnrealized holeArg) (some "function 0 node 1: what it leaves")
#guard !((checkRun holeArg).of "NoHoleObserved").isEmpty

/-! ## An owned argument temporary of another shape than its parameter's type

A check of a clause, not an instance. The self-tail call of `selfTransfer`
writes a `u64` to the temporary `$arg1` that the transfer moves into the
parameter `left: Box<u64>`. On the model as first written the transfer's step
did not realize its node, since it leaves `left` live holding a value of
another shape (`fitsAfter`), so no statement was false of this code. The frame
at the transfer's node, before that step, holds a temporary its parameter's
type does not take, which the frame invariant does not admit (`fitsIn`), so a
step that leaves it must not realize its node: an owned argument temporary is
now of its parameter's type's shape where the tail call writes it
(`fitsAfter`), and holds the argument's value there (`evWrites`), which is
checked first, and the tail call's step is the first not to realize its
node. -/

/-- `selfTransfer` with the tail call's row writing `5` to `$arg1`. -/
def misfitTailArg : Lowered :=
  { selfTransfer.low with
    patch := [((1, 4), patchRow (fun p v =>
      match p with
      | ⟨.binding _ "$arg1", []⟩ => .owned (u 5)
      | _ => v) id)] }

#guard premisesHold misfitTailArg
#eval expectEq "misfitTailArg's first unrealized step" (firstUnrealized misfitTailArg)
  (some "function 1 node 4: what it writes")
#guard writesAndFits misfitTailArg (1, 4) ==
  some (false, [("fitsAfter", false), ("pendingFit", true), ("retFits", true), ("openStateFit", true)])
#eval expectEq "misfitTailArg's first frames that do not agree" (((checkRun misfitTailArg).of "FrameAgrees").take 2)
  ["function 1 node 5", "function 1 node 0"]

/-! ## A reference argument of another type than its parameter's

`CallEntryAgrees`. The caller passes `&x` with `x: Token` for the parameter
`r: &u64`. The callee's first row is undefined. The caller now fails
`rowSources` at the call. In the raw run the place `r` selects on entry
holds a value without `u64`'s shape, and the frame disagrees with the analysis.
`RealizesProgram` now takes calls typed as their callees' signatures say
(`callsTyped`), which this call is not. -/

/-- `look(&x)` with `x: Token`, where `look(r: &u64)`'s row stops. -/
def wrongRefType : Lowered :=
  { prog := [{
      locals := [("x", "Token", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1)])] [1],
        nd [.call 1 [.ref (B "x")] [] none false] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("r", "u64", .ref)], row := [rowReads "r"], nodes := [nd [retUnit] []] }],
    patch := [((1, 0), fun _ => .outside "a row that stops")] }

/-- Whether, at the first step at `pt`, the reference parameter `x` of the
running frame holds a reference to a place whose value does not have the shape
of type `t`. -/
def paramMisfitAt (L : Lowered) (pt : Pt) (x : String) (t : T) : Bool :=
  match stepAt L pt with
  | some (m, f, _) =>
    match m.store.root? (.binding f.act x) with
    | some (.ref q _) =>
      match m.store.get? q with
      | some (.owned v) => !fitsTy cells t v
      | _ => false
    | _ => false
  | none => false

#guard programPremisesHold wrongRefType
#eval expectEq "wrongRefType's unrealized steps" ((checkRun wrongRefType).of "realizes")
  ["function 0 node 1: what it forms"]
#guard paramMisfitAt wrongRefType (1, 0) "r" "u64"
#eval expectEq "wrongRefType's first frame that does not agree" (((checkRun wrongRefType).of "FrameAgrees").head?)
  (some "function 1 node 0")
#guard !callsTyped cells wrongRefType.prog

/-! ## A formation of another type than its reference variable's

`FramesAgree`, through the conjunct that a valid reference holds a place of
its declared type's shape. `main` declares `r: &u64` and forms `r = &x` with
`x: Token`. The formation now fails `rowSources`. In the raw run `r` is valid
and selects a place holding a `Token`, so the frame does not agree at the next
node: nothing typed a formation (`evTyped` typed calls, updates, returns and
transfers), and `wrongRefType`'s correction was for arguments. `callsTyped`
now types each formation and each binder of a selection through a reference
as its reference variable is declared, which this formation is not. -/

/-- `r = &x` with `x: Token` and `r: &u64`. -/
def mistypedFormation : Lowered :=
  { prog := [{
      locals := [("x", "Token", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1)])] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.scopeExit [["x", "r"]]] [3],
        nd [retStatus 0] []] }] }

#guard programPremisesHold mistypedFormation
#eval expectEq "mistypedFormation's unrealized steps" ((checkRun mistypedFormation).of "realizes")
  ["function 0 node 1: what it forms"]
#eval expectEq "mistypedFormation's first frame that does not agree"
  (((checkRun mistypedFormation).of "FrameAgrees").head?) (some "function 0 node 2")
#guard !callsTyped cells mistypedFormation.prog
#guard !premisesHold mistypedFormation

/-! ## A reference argument of another storage shape

`FramesAgree`, through `CallEntryAgrees`. `main` holds `s: Slots<u64>` with
one of its two slots filled and calls `f(&s)`, whose parameter is
`a: &Array<u64>`. A reference agrees with a parameter in kind exactly when the
two are of one kind with one referent or element type [TYPE-8]; only a range
argument agrees by its element type. `callsTyped` as first written compared
element types for every argument, so it admitted the call. In the raw run
at `f`'s entry the place `a` selects holds a window
whose length is not its capacity, which `Array<u64>` does not take (at the
commit `LEAN-L4.md` names). It now compares element types only for an argument
that forms a range (`RPlace.formsRange`), and refuses the call. -/

/-- `main` passes `&s`, a `Slots<u64>` of length 1 and capacity 2, to
`f(a: &Array<u64>)`. -/
def slotsAsArray : Lowered :=
  { prog := [{
      locals := [("s", "Slots<u64>", .own)],
      nodes := [
        nd [.init "s" (.leaf (lit (storage 1 2 0 [some (u 1), none])))] [1],
        nd [.call 1 [.ref (B "s")] [] none false] [2],
        nd [.scopeExit [["s"]]] [3],
        nd [retStatus 0] []] },
    { params := [("a", "Array<u64>", .ref)], row := [rowReads "a"],
      nodes := [nd [retUnit] []] }] }

#guard programPremisesHold slotsAsArray && tailArgsFromParams cells slotsAsArray.pr slotsAsArray.prog &&
  (rowsMissed slotsAsArray).isEmpty
#eval expectEq "slotsAsArray's first frame that does not agree" (((checkRun slotsAsArray).of "FrameAgrees").head?)
  (some "function 1 node 0")
#eval expectEq "slotsAsArray's argument and the callee's result" ((checkRun slotsAsArray).of "realizes")
  ["function 0 node 1: what it forms", "function 1 node 0: what it leaves"]
#guard !callsTyped cells slotsAsArray.prog

/-! ## A self-tail call that passes a reference to its own storage

A check of a premise, not an instance. `f(more, r: &Box<u64>)` passes `&x`, a
local box of its own, through its self-tail call; the scope exit after the
call releases `x`, and the transfer moves the reference into `r`. The code is
the lowering, unchanged. On the model as first written every step realized
its node and no statement was false of the run: `x`'s root still exists,
holding no value, so `r`, valid by the judgment, selects an existing place,
and the read through it at node 4 is not defined. Now every step before the
transfer realizes its node, and after the release of `x` the frame at the
transfer's node does not agree: its temporary `$arg1` refers to a place
holding no value (`fitsIn`). Only the transfer's step, which leaves `r` and
its entry target selecting that place (`fitsAfter`), does not realize its
node. The obligations prove
the invariant one step at a time, so the one for the release of `x` needs a
premise that excludes it: `RealizesProgram` takes self-tail calls that pass
only places under the function's reference parameters (`tailArgsFromParams`,
FN-10's second condition), which this call does not; the transfer of
`selfTransferRange`, which passes `bytes^`, does. -/

/-- `main` passes `&y` to `f(true, &y)`, which passes `&x` to itself. -/
def ownArgThroughTail : Lowered :=
  { prog := [{
      locals := [("y", "Box<u64>", .own)],
      nodes := [
        nd [.init "y" (.leaf (lit (boxed (u 1))))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (B "y")] [] none false] [2],
        nd [.scopeExit [["y"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("r", "Box<u64>", .ref)],
      locals := [("x", "Box<u64>", .own)], row := [rowReads "r"],
      nodes := [
        nd [.branch (B "more")] [1, 4],
        nd [.init "x" (.leaf (lit (boxed (u 5))))] [2],
        nd [.call 1 [.own (lit (bool false)), .ref (B "x")] [] none true,
          .scopeExit [["x"], ["more", "r"]]] [3],
        nd [.transfer 1 2] [],
        nd [.read (via "r")] [5],
        nd [.scopeExit [["more", "r"]]] [6],
        nd [retUnit] []] }] }

#guard programPremisesHold ownArgThroughTail && callsTyped cells ownArgThroughTail.prog
#eval expectEq "ownArgThroughTail's frames that do not agree at the transfer"
  ((checkRunUntil ownArgThroughTail (· == (1, 3))).of "FrameAgrees")
  ["function 1 node 3"]
#eval expectEq "ownArgThroughTail's first unrealized step" (firstUnrealized ownArgThroughTail)
  (some "function 1 node 3: what it leaves")
#guard ((checkRun ownArgThroughTail).of "ValidReferenceExists").isEmpty
#guard (checkRun ownArgThroughTail).stuck ownArgThroughTail
#eval expectEq "where ownArgThroughTail stops" ((rootFrame (checkRun ownArgThroughTail).machine).map (·.2.point))
  (some (1, 4))
#guard !tailArgsFromParams cells ownArgThroughTail.pr ownArgThroughTail.prog
#guard tailArgsFromParams cells selfTransferRange.low.pr selfTransferRange.low.prog

/-! ## A loop head's summary of a reference its body ended

`HeaderSummaryCovers`. `r = &w[0]` on a ring is formed before a loop whose
body sets the whole of `w` to a ring with another `head`, which ends `r`. On
the second arrival at the loop's head `r` still holds the slot it was formed
with, and `w[0]`, its one location there, selects the other slot. The
statement now speaks of the references the header's description holds valid,
and it holds `r` invalid there. -/

/-- `r = &w[0]`, then a loop that sets `w` to a ring whose `head` is 1. -/
def headMovedInLoop : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("more", "bool", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 2 0 [some (u 1), some (u 2)])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "r" (at_ "w" [.index "Ring<u64>" 0])] [3],
        nd [.branch (B "more")] [4, 6],
        nd [.assign (B "w") (.leaf (lit (storage 2 2 1 [some (u 3), some (u 4)]))), .scopeExit []] [5],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["w", "more", "r"]]] [7],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 0 (B "w"))] }

/-- The machine and the root frame one step after the first step at `via`. -/
def stepAfter (L : Lowered) (via : Pt) : Option (Machine Pt × Frame Pt) :=
  match pick L {} (checkRunUntil L (· == via)).machine with
  | some m => (rootFrame m).map fun (_, f) => (m, f)
  | none => none

/-- Whether, one step after the first step at `via`, the root frame is at
`pt` and the reference variable `x` holds a place that none of the locations
the analysis's state on entry to `pt` gives it selects; and the holder there
with its validity. -/
def headerHolder (L : Lowered) (via pt : Pt) (x : String) : Option (Bool × Holder T) :=
  match stepAfter L via, L.prog[pt.1]? with
  | some (m, f), some b =>
    match ((analyzeBody cells (L.pr pt.1) b).pass.ins[pt.2]?).bind id with
    | some a =>
      if f.point != pt then none else
      (a.holders.find? (·.name == x)).map fun hd =>
        ((heldTargets m.store (.binding f.act x)).any fun q =>
          !hd.targets.any fun l => concretizesB cells (valOf [] f.act) m.store f.act l q, hd)
    | none => none
  | _, _ => none

#guard premisesHold headMovedInLoop
#guard realizedThroughout (checkRun headMovedInLoop)
#guard ((headerHolder headMovedInLoop (0, 5) (0, 3) "r").map (·.1)) == some true
#guard ((headerHolder headMovedInLoop (0, 5) (0, 3) "r").map (·.2.invalid.isSome)) == some true

/-! ## A reference parameter rebound in its body

`FramesAgree`. `rebindParam`'s callee forms `s = &r^.0`, then rebinds its
reference parameter `r = &local` [REF-1]. A path rooted at the parameter's
target names what the caller passed, `o`, and the analysis gives `s` the
location `r^.0` there. On the model as first written that root was read from
the parameter's own binding, so after the rebinding `s`'s location selected
`local.0` while `s` held `o.0`: every step realized its node, and the frames
that did not agree were the callee's after the rebinding and, by the
argument clause, the caller's (`function 1 node 3`, `function 0 node 2: what
it passed`, at the commit `LEAN-L4.md` names). Each reference parameter now
keeps the target it was passed on entry in a binding of its own
(`entryName`), which a call binds beside it (`Body.boundNames`) and a self
transfer writes beside it, and `rootSel` reads it; the run is clean
(`acceptedRuns`). -/

#guard premisesHold rebindParam.low
#guard realizedThroughout (checkRun rebindParam.low) && ((checkRun rebindParam.low).of "FrameAgrees").isEmpty

/-- `exchangeTransfer` with its transfer writing `dst`'s reference, which
`$arg2` passes, into the binding that keeps `src`'s entry target. -/
def swappedEntry : Lowered :=
  { exchangeTransfer.low with
    patch := [((1, 4), patchRow (fun p v =>
      match p with
      | ⟨.binding _ x, []⟩ => if x == entryName "src" then .ref (Place.binding ([], 0) "x") else v
      | _ => v) id)] }

/-- Whether, at the first step at `pt`, the step leaves each reference
parameter and its entry target holding the same reference (`entryHeld`). -/
def entryHeldAt (L : Lowered) (pt : Pt) : Option Bool :=
  match stepAt L pt, nodeAt? cells L.prog L.pr pt.1 pt.2 with
  | some (_, f, .ok store _ _), some (c, _, node) => some (entryHeld c store f.act node.evs)
  | _, _ => none

/- A check of the clause on a self transfer: `exchangeTransfer`'s transfer
leaves `src` and its entry target holding one reference, and `swappedEntry`'s
does not, so its step is the first not to realize its node. -/
#guard entryHeldAt exchangeTransfer.low (1, 4) == some true
#guard entryHeldAt swappedEntry (1, 4) == some false
#eval expectEq "swappedEntry's first unrealized step" (firstUnrealized swappedEntry)
  (some "function 1 node 4: what it leaves")

/-- `delegatePair` with `main`'s call binding the entry target of `f`'s `r`
to `x`, which its argument `&y` does not select, while `r` is bound to `y`. -/
def crossedEntry : Lowered :=
  { delegatePair.low with
    patch := [((0, 2), patchRow (fun _ v => v) (fun ctl =>
      match ctl with
      | .call e args d r =>
        .call e (args.map fun (n, h) => if n == entryName "r" then (n, .ref (Place.binding ([], 0) "x")) else (n, h)) d r
      | c => c))] }

/- A check of the clause on a call: the call binds each reference parameter's
entry target with the parameter's argument (`callArgsMatch`), and
`crossedEntry`'s call step, whose accesses and control names are its node's,
is the first not to realize its node. -/
#eval expectEq "crossedEntry's first unrealized step" (firstUnrealized crossedEntry)
  (some "function 0 node 2: what it leaves")

/-! ## A reference parameter under another, unreached

`FramesAgree` and `StaticValidityIsRefValid`. `paramUnderParam`'s `main`
calls `f(&w, &w[1])` on a window of two, and `f`, whose row writes `p^` and
has no entry for `r`, assigns a window of length 1 through `p^`, which leaves
`r`'s target, the slot at offset 1, holding no value. EFF-5 compares only the
paths the callee's row names, so the call is accepted. On the model as first
written the clause that each valid reference parameter's target holds a
value of its type (`fitsAfter`) refused the assignment's step (`function 1
node 0: what it leaves`, at the first commit `LEAN-L4.md` names for this
case). That clause now speaks of the reference parameters the body's row
reaches (`Body.inRow`). The analysis then still held `r` valid after the
assignment, which the trace had ended as a write of a proper prefix of
`w[1]` (`function 1 node 1: r`, at the second commit): its prefix judgment
compared the depths of `p^` and `r^` below their own roots, which say nothing
of where the caller's two targets lie. Below two different roots one of
which is a reference parameter the judgment is now conservative
(`depthsUnknown`): a write may be a proper prefix of every place it is not
judged disjoint from [REF-2]. The analysis ends `r` at the assignment, and the
run is clean (`acceptedRuns`). Where `f` also reads `r^`, its row reads it,
its nodes answer that `p^` and `r^` are apart, as the row does, and the
call's written entry `w` is not apart from the read entry `w[1]`
(`refArgsApart`). -/

#guard premisesHold paramUnderParam.low
#guard realizedThroughout (checkRun paramUnderParam.low)

/-- Whether the analysis of function `fn` of `L` holds the reference `r`
valid on entry to node `j` (`staticValid`). -/
def validAt (L : Lowered) (fn j : Nat) (r : String) : Bool :=
  match L.prog[fn]? with
  | some b => staticValid (analyzeBody cells (L.pr fn) b) j r
  | none => false

#guard !validAt paramUnderParam.low 1 1 "r"
#guard ((checkRun paramUnderParam.low).of "StaticValidityIsRefValid").isEmpty

/- A write of `p^.0` may be a proper prefix of `r^`, so `ContentWriteKeepsValidity`
speaks of a write and a reference on one root; where the derivation answers
that the two are apart, it is not. `writeThenRead`'s read of `r^.0` after its
call writes `p^` is refused [REF-2] where `f`'s nodes answer nothing. -/
#guard mayProperPrefix cells (fun _ => false) (.path ⟨.refParam "p", [.field 0]⟩) (.path ⟨.refParam "r", []⟩)
#guard !mayProperPrefix cells (fun q => q == .apart ⟨.refParam "p", [.field 0]⟩ ⟨.refParam "r", []⟩)
  (.path ⟨.refParam "p", [.field 0]⟩) (.path ⟨.refParam "r", []⟩)
#guard !accepted cells (fun _ _ _ => false) writeThenRead.low.prog

/-- `writeThenRead` with `f`'s row `writes(p^), reads(r^.0)`, what its body
reads, and the `.apart` pair that row gives. -/
def narrowRowRead : Lowered :=
  { writeThenRead.low with
    prog := writeThenRead.low.prog.set 1
      { (writeThenRead.low.prog.getD 1 {}) with row := [rowWrites "p", rowReads "r" [.field 0]] },
    facts := apartBoth 1 ⟨.refParam "p", []⟩ ⟨.refParam "r", [.field 0]⟩ }

/-- The nodes of function `fn` of `L` at which the analysis rejects. -/
def rejectedNodes (L : Lowered) (fn : Nat) : List Nat :=
  match L.prog[fn]? with
  | some b => (analyzeBody cells (L.pr fn) b).rejections.map (·.node)
  | none => []

/- A narrow row keeps the reference. The call's write of `p^` is compared with
`r`'s whole target, which no row entry of `r` covers, so no answer keeps the
two apart. The row names `r^.0` below that target and the answer keeps `p^`
apart from it, so `p^` is no place above `r^`, and `r` stays valid
(`reachedApart`) [REF-2]. -/
#guard (rowsMissed narrowRowRead).isEmpty && apartOffRowIn narrowRowRead == 0
#guard accepted cells narrowRowRead.pr narrowRowRead.prog
#eval expectEq "narrowRowRead's nodes the analysis rejects in f" (rejectedNodes narrowRowRead 1) []
#guard premisesHold narrowRowRead
#guard
  let r := checkRun narrowRowRead
  r.machine.ended.isSome && r.exit == some 0 && r.findings.isEmpty && r.releasedOnce

/-- `narrowRowRead` whose `f` reads `r^.1` alone, forms `s = &r^.0` before the
write and passes `s` on after it to a callee that never reads it: the row
names a place of `r`, none at or below what `s` selects. With `kept` false the
last call passes `&r^.1`, which the row names. -/
def otherFieldRow (kept : Bool) : Lowered :=
  { writeThenRead.low with
    prog := [writeThenRead.low.prog.getD 0 {},
      { params := [("p", "Pair", .ref), ("r", "Pair", .ref)], locals := [("s", "u64", .ref)],
        row := [rowWrites "p", rowReads "r" [.field 1]],
        nodes := [
          nd [.formRef "s" (via "r" [.field (if kept then 0 else 1)])] [1],
          nd [.call 2 [.ref (via "p")] [via "p"] none false] [2],
          nd [.call 3 [.ref (via "s")] [] none false] [3],
          nd [.read (via "r" [.field 1])] [4],
          nd [.scopeExit [["s"]]] [5],
          nd [retUnit] []] },
      writeThenRead.low.prog.getD 2 {},
      { params := [("x", "u64", .ref)], row := [], nodes := [nd [retUnit] []] }],
    facts := apartBoth 1 ⟨.refParam "p", []⟩ ⟨.refParam "r", [.field 1]⟩ }

/- A known difference from the draft, not a hazard caught. The draft's REF-2
keeps every reference below another parameter across a write of `p^`, since the
body may form such a reference and pass it on without a read. The model keeps
only those that some place the caller compared lies at or below, which is what
its proof has from the call; so it refuses more, and admits nothing the draft
refuses. -/
#eval expectEq "otherFieldRow's nodes the analysis rejects in f" (rejectedNodes (otherFieldRow true) 1) [2]
#guard accepted cells (otherFieldRow false).pr (otherFieldRow false).prog

/-- `paramUnderParam` whose `f` reads `r^` after the assignment, its nodes
answering that `p^` and `r^` are apart, as its row does. -/
def paramUnderParamRead : Lowered :=
  { paramUnderParam.low with
    prog := paramUnderParam.low.prog.set 1
      { params := [("p", "Slots<u64>", .ref), ("r", "u64", .ref)], row := [rowWrites "p", rowReads "r"],
        nodes := [
          nd [.assign (via "p") (.leaf (lit (storage 1 2 0 [some (u 1), none]))), .scopeExit []] [1],
          nd [.read (via "r")] [2],
          nd [retUnit] []] },
    facts := apartBoth 1 ⟨.refParam "p", []⟩ ⟨.refParam "r", []⟩ }

#guard programPremisesHold paramUnderParamRead && callsTyped cells paramUnderParamRead.prog
#eval expectEq "paramUnderParamRead's row premises it misses" (rowsMissed paramUnderParamRead) ["refArgsApart"]

/-! ## Two reference parameters exchanged by a self transfer

`FramesAgree`. `exchangeTransfer`'s `step(more, src, dst)` transfers to
`step(false, &dst^, &src^)`. The argument clause as first written required
the reference a parameter holds to be under the caller's argument at the
same position, which after the transfer it is not (`function 0 node 3: what
it passed`, at the commit `LEAN-L4.md` names). It now requires it to be under
some reference argument of the call, and the run is clean (`acceptedRuns`). -/

#guard premisesHold exchangeTransfer.low
#guard realizedThroughout (checkRun exchangeTransfer.low) && ((checkRun exchangeTransfer.low).of "FrameAgrees").isEmpty

/-! ## Calls whose rows are not what their bodies and callers do

Checks of the row premises over chapter 7's view. In `writeThroughCall`, `main`
calls `f(&w, &w[1])`, whose row writes `p^` and reads `r^`, and whose nodes
answer that the two are apart, as the row does; `f` passes `&p^` to `g`, which
assigns a window of length 1 through it, then reads `r^`: the written entry
`w` is not apart from the read entry `w[1]` (`refArgsApart`), and `f`'s frame
does not agree from its entry on (`rowsApartHeld`). With `f`'s row reading
`p^` in place of writing it, and `f` returning after its call, `g`'s written
entry is under no written entry of `f` (`rowsCover`); two `reads` entries are
not apart, so a read of `r^` after the call would be refused [REF-2]. In
`unlistedWrites`, `main` forms `r = &w[1]` and calls `g(&w)`, whose row writes
`q^`, recording no written path: the analysis keeps `r` valid, which the
call's written paths, `g`'s substituted `writes` entry, would end
(`writesFromRows`). In `passedOnRead`, `f`, whose row writes only `p^`, passes
`&r^` to `g`, whose row reads `s^`, then assigns a window of length 1 through
`p^`: `g`'s read entry is under no entry of `f`'s (`rowsCover`); with `f`'s
row reading `r^` too, the call of `f` is refused as `writeThroughCall`'s is
(`refArgsApart`). With the assignment before the call, the analysis would end
`r` there and refuse to pass it [REF-2]: the premise is what keeps a
callee's reached parameter reached in its caller, the step of the frame
invariant's argument at a call (`LEAN-L4.md`). -/

/-- `main` calls `f(&w, &w[1])`, and `f` passes `&p^` to a `g` that writes
it, then reads `r^`. -/
def writeThroughCall : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.ref (B "w"), .ref (at_ "w" [.index "Slots<u64>" 1])] [B "w"] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Slots<u64>", .ref), ("r", "u64", .ref)], row := [rowWrites "p", rowReads "r"],
      nodes := [
        nd [.call 2 [.ref (via "p")] [via "p"] none false] [1],
        nd [.read (via "r")] [2],
        nd [retUnit] []] },
    { params := [("q", "Slots<u64>", .ref)], row := [rowWrites "q"],
      nodes := [
        nd [.assign (via "q") (.leaf (lit (storage 1 2 0 [some (u 1), none]))), .scopeExit []] [1],
        nd [retUnit] []] }],
    facts := apartBoth 1 ⟨.refParam "p", []⟩ ⟨.refParam "r", []⟩ }

/-- `writeThroughCall` with `f`'s row reading `p^` in place of writing it,
`main`'s call recording no written path, and `f` returning after its call. -/
def writeThroughCallUnlisted : Lowered :=
  { prog := (writeThroughCall.prog.set 0 { (writeThroughCall.prog.getD 0 {}) with
        nodes := ((writeThroughCall.prog.getD 0 {}).nodes.set 1
          (nd [.call 1 [.ref (B "w"), .ref (at_ "w" [.index "Slots<u64>" 1])] [] none false] [2])) }).set 1
      { params := [("p", "Slots<u64>", .ref), ("r", "u64", .ref)], row := [rowReads "p", rowReads "r"],
        nodes := [
          nd [.call 2 [.ref (via "p")] [via "p"] none false] [1],
          nd [retUnit] []] } }

#guard programPremisesHold writeThroughCall && callsTyped cells writeThroughCall.prog
#eval expectEq "writeThroughCall's row premises it misses" (rowsMissed writeThroughCall) ["refArgsApart"]
#eval expectEq "writeThroughCall's first frame that does not agree"
  (((checkRun writeThroughCall).of "FrameAgrees").head?) (some "function 1 node 0")
#guard programPremisesHold writeThroughCallUnlisted && callsTyped cells writeThroughCallUnlisted.prog
#eval expectEq "writeThroughCallUnlisted's row premises it misses" (rowsMissed writeThroughCallUnlisted)
  ["rowsCover"]

/-- `main` forms `r = &w[1]`, calls `g(&w)` recording no written path, and
reads `r^`, where `g` assigns a window of length 1 through its parameter. -/
def unlistedWrites : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("r", "u64", .ref), ("v", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.formRef "r" (at_ "w" [.index "Slots<u64>" 1])] [2],
        nd [.call 1 [.ref (B "w")] [] none false] [3],
        nd [.init "v" (.leaf (bare (via "r")))] [4],
        nd [.scopeExit [["w", "r", "v"]]] [5],
        nd [retStatus 0] []] },
    { params := [("q", "Slots<u64>", .ref)], row := [rowWrites "q"],
      nodes := [
        nd [.assign (via "q") (.leaf (lit (storage 1 2 0 [some (u 1), none]))), .scopeExit []] [1],
        nd [retUnit] []] }] }

#guard programPremisesHold unlistedWrites && callsTyped cells unlistedWrites.prog
#eval expectEq "unlistedWrites' row premises it misses" (rowsMissed unlistedWrites) ["writesFromRows"]
#eval expectEq "unlistedWrites' run: stuck, and the first reference valid by the analysis and not by the trace"
  (let r := checkRun unlistedWrites; (r.stuck unlistedWrites, (r.of "StaticValidityIsRefValid").head?))
  (true, some "function 0 node 3: r")

/-- `main` calls `f(&w, &w[1])`; `f`, whose row writes `p^`, passes `&r^` to
`g`, whose row reads `s^`, then assigns a window of length 1 through `p^`. -/
def passedOnRead : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.ref (B "w"), .ref (at_ "w" [.index "Slots<u64>" 1])] [B "w"] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Slots<u64>", .ref), ("r", "u64", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.call 2 [.ref (via "r")] [] none false] [1],
        nd [.assign (via "p") (.leaf (lit (storage 1 2 0 [some (u 1), none]))), .scopeExit []] [2],
        nd [retUnit] []] },
    { params := [("s", "u64", .ref)], row := [rowReads "s"],
      nodes := [
        nd [.read (via "s")] [1],
        nd [retUnit] []] }] }

/-- `passedOnRead` with `f`'s row reading `r^` too. -/
def passedOnReadListed : Lowered :=
  { passedOnRead with
    prog := passedOnRead.prog.set 1 { (passedOnRead.prog.getD 1 {}) with row := [rowWrites "p", rowReads "r"] } }

#guard programPremisesHold passedOnRead && callsTyped cells passedOnRead.prog
#eval expectEq "passedOnRead's row premises it misses" (rowsMissed passedOnRead) ["rowsCover"]
#guard programPremisesHold passedOnReadListed && callsTyped cells passedOnReadListed.prog
#eval expectEq "passedOnReadListed's row premises it misses" (rowsMissed passedOnReadListed) ["refArgsApart"]

/-! ## Rows narrower than their arguments

EFF-5 compares the paths the callee's row names, substituted with the
arguments, not the arguments' whole places. `fieldBeside` passes `&x` and
`&x.1` to a callee whose row writes only `p^.0`, and `narrowRowDelegate`'s
callee passes both on to one whose row writes only `q^.0`; both meet
`refArgsApart`, and their runs are clean (`acceptedRuns`). A comparison of
whole arguments refuses both (`wholeArgsApart`), and admits `delegatePair`,
whose arguments are apart as wholes. -/

/-- Whether every call and update keeps the whole place of each reference
argument whose parameter has a `writes` entry apart from every other
reference argument's, judged as `refArgsApart` judges, in the state before
the event: a comparison of whole arguments, wider than EFF-5's. -/
def wholeArgsApart (L : Lowered) : Bool :=
  programEvsAll cells L.pr L.prog fun _ _ c st e =>
    let apart := fun (cb : Body T) (args : List (Arg T)) (off : Nat) =>
      (List.range args.length).all fun i => (List.range args.length).all fun i' =>
        i == i' ||
          match args[i]?, args[i']?, cb.params[i + off]? with
          | some (.ref p), some (.ref q), some (x, _, _) =>
            !(cb.row.any fun e => e.path.param == x && e.cat == .writes) ||
              (resolve st p).all fun l => (resolve st q).all fun m => !overlapsLoc c.tc c.proves l m
          | _, _, _ => true
    match e with
    | .call f args _ _ _ => ((L.prog[f]?).map fun cb => apart cb args 0).getD true
    | .update _ f args _ => ((L.prog[f]?).map fun cb => apart cb args 1).getD true
    | _ => true

#guard [fieldBeside, narrowRowDelegate].all fun c => refArgsApart cells c.low.pr c.low.prog && !wholeArgsApart c.low
#guard wholeArgsApart delegatePair.low

/-! ## A loop head entered with a description a later round changed

`StaticValidityIsRefValid`, `ValidReferenceExists`'s premise and the frame
invariant, through the analysis. A loop head took its entering edges'
description of a reference variable only in the first round of the header
summaries; from the second round on, the summary of the round before stood
in its place. So what an earlier loop's summary, or an enclosing loop's,
added to the entering description after the first round never reached the
head: an ended validity, or another target.

`afterLoop`: `r = &w[1]`, a loop whose body takes the last element of `w`,
which ends `r` [OP-10], then a second loop whose head reads `r^`. In the
first round the first loop's head holds `r` valid, and so does the edge that
leaves it for the second loop; the first loop's summary then ends `r`, and
the second round's entering edge of the second loop holds `r` invalid, which
the second loop's summary of the first round replaced. The program was
accepted, and its run reads the slot the take emptied.

`insideLoop`: `r = &a`, an outer loop whose body holds an inner loop that
reads `r^` and then rebinds `r = &b`. The outer summary gains `b` in the
first round; the inner head kept its first round's `a` alone. On the second
arrival at the inner head `r` holds `b`, which no location of the head's
description selects.

A header's state now reads what its entering edges deliver in every round,
and joins it with what its backedges added in the rounds before
(`enterHolders`), which is all its summary keeps (`headerHolders`,
`keepHolders`): `afterLoop` is refused at the read [REF-2], and `insideLoop`'s
inner head holds both targets and its run is clean. -/

/-- `r = &w[1]`; a loop that takes `w`'s last element once; a loop whose head
reads `r^`. -/
def afterLoop : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("more", "bool", .own), ("r", "u64", .ref), ("y", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 4 0 [some (u 1), some (u 2), none, none])))] [1],
        nd [.init "more" (.leaf (lit (bool true))), .formRef "r" (at_ "w" [.index "Slots<u64>" 1])] [2],
        nd [.branch (B "more")] [3, 4],
        nd [.pop (B "w") "y", .assign (B "more") (.leaf (lit (bool false))), .scopeExit [["y"]]] [] (some 2),
        nd [.read (via "r"), .branch (B "more")] [5, 6],
        nd [] [] (some 4),
        nd [.scopeExit [["w", "more", "r"]]] [7],
        nd [retStatus 0] []] }] }

/-- `r = &a`; an outer loop, run twice, whose body holds an inner loop whose
head reads `r^`, and then `r = &b`. -/
def insideLoop : Lowered :=
  { prog := [{
      locals := [("a", "u64", .own), ("b", "u64", .own), ("more", "bool", .own), ("first", "bool", .own),
        ("inner", "bool", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "a" (.leaf (lit (u 1))), .init "b" (.leaf (lit (u 2)))] [1],
        nd [.init "more" (.leaf (lit (bool true))), .init "first" (.leaf (lit (bool true))),
            .init "inner" (.leaf (lit (bool false))), .formRef "r" (B "a")] [2],
        nd [.branch (B "more")] [3, 8],
        nd [.read (via "r"), .branch (B "inner")] [4, 5],
        nd [] [] (some 3),
        nd [.formRef "r" (B "b"), .branch (B "first")] [6, 7],
        nd [.assign (B "first") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [.scopeExit [["a", "b", "more", "first", "inner", "r"]]] [9],
        nd [retStatus 0] []] }] }

/-- The roots of the locations the analysis's state on entry to `pt` gives
reference variable `x`. -/
def rootsAt (L : Lowered) (pt : Pt) (x : String) : List String :=
  match L.prog[pt.1]? with
  | some b =>
    match ((analyzeBody cells (L.pr pt.1) b).pass.ins[pt.2]?).bind id with
    | some a =>
      ((a.holders.find? (·.name == x)).map fun h => h.targets.map fun l =>
        match l.root with
        | .binding y => y
        | .refParam y => "^" ++ y
        | .constant y => "const " ++ y
        | .state y => "state " ++ y).getD []
    | none => []
  | none => []

/-- The model's rejections of a program, each as its rule and node. -/
def rejectionsOf (L : Lowered) : List String :=
  (checkOwnership cells L.pr L.prog).map fun r => s!"{r.rule} at node {r.node}"

#guard !validAt afterLoop 0 2 "r" && !validAt afterLoop 0 4 "r"
#eval expectEq "afterLoop: the model's rejections" (rejectionsOf afterLoop) ["REF-2 at node 4"]
#guard (unsettledIn cells afterLoop).isEmpty

#guard premisesHold insideLoop
#eval expectEq "insideLoop: the roots of r at the outer head" (rootsAt insideLoop (0, 2) "r") ["a", "b"]
#eval expectEq "insideLoop: the roots of r at the inner head" (rootsAt insideLoop (0, 3) "r") ["a", "b"]
#eval expectEq "insideLoop: its run's exit and findings"
  (let r := checkRun insideLoop; (r.exit, r.findings.take 3, r.releasedOnce)) (some 0, [], true)

/-! ## A loop head at a body's entry node

The frame invariant, through the analysis. The state on entry to node 0 was
the entry state alone, whatever returned to it: a backedge to node 0
delivered its description of a reference variable to no state. `walk(p, q)`
branches on `p^` at its entry node, and its body rebinds `p = &q^` and
continues. On the second arrival `p` holds `q`'s target, and the state there
gave `p` its own entry target alone. The entry state is now joined with the
summary of a header at node 0 as any header's entering description is
(`enterHolders`): the state gives `p` both targets, and the run is clean. -/

/-- `walk(&x, &y)`, where `walk(p, q)`'s entry node branches on `p^` and its
body rebinds `p = &q^` and returns to it. -/
def entryLoop : Lowered :=
  { prog := [{
      locals := [("x", "bool", .own), ("y", "bool", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (bool true))), .init "y" (.leaf (lit (bool false)))] [1],
        nd [.call 1 [.ref (B "x"), .ref (B "y")] [] none false] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "bool", .ref), ("q", "bool", .ref)], row := [rowReads "p", rowReads "q"],
      nodes := [
        nd [.branch (via "p")] [1, 2],
        nd [.formRef "p" (via "q")] [] (some 0),
        nd [.scopeExit [["p", "q"]]] [3],
        nd [retUnit] []] }] }

#guard premisesHold entryLoop
#eval expectEq "entryLoop: the roots of p at walk's entry node" (rootsAt entryLoop (1, 0) "p") ["^p", "^q"]
#eval expectEq "entryLoop: its run's exit and findings"
  (let r := checkRun entryLoop; (r.exit, r.findings.take 3, r.releasedOnce)) (some 0, [], true)

/-! ## The remaining node of an owner whose type lacks drop

`NodropNeverReleased` excludes every release of a type declared nodrop.
A field move ends the owner [WIN-3]. Its remaining node has the original
type, which may lack drop through the field just taken. [PROV-7] checks
the declaration of each enclosing owner and the parts left behind. -/

/-- Move a projection of a Guard or its wrapper into `b`. -/
def guardProjection (steps : List (StepR T)) (ty : T := "Guard")
    (field : Owned := boxed (u 1)) : Lowered :=
  { prog := [{
      locals := [("g", ty, .own), ("b", "Box<u64>", .own)],
      nodes := [
        nd [.init "g" (.agg false 0 [lit field])] [1],
        nd [.init "b" (.leaf (mv (at_ "g" steps))), .scopeExit []] [2],
        nd [.scopeExit [["g", "b"]]] [3],
        nd [retStatus 0] []] }] }

/-- `g: Guard`, then `b = move g.0`. -/
def shellOfLinear : Lowered := guardProjection [.field 0]

/-- The declaration is one step below the ordinary wrapper. -/
def nestedGuard : Lowered :=
  guardProjection [.field 0, .field 0] "Wrapper" (strct [boxed (u 1)])

/-- The types of the releases node `pt` owes, in the state the analysis gives
on entry to it. -/
def releaseTypes (L : Lowered) (pt : Pt) : List T :=
  match L.prog[pt.1]? with
  | some b =>
    match ((analyzeBody cells (L.pr pt.1) b).pass.ins[pt.2]?).bind id, b.nodes[pt.2]? with
    | some a, some node => (nodeReleases (ctxAt cells (L.pr pt.1) b pt.2) a node.evs).1.map (·.2)
    | _, _ => []
  | none => []

/-- The ownership judgment ranges over paths even when the final type
cannot be resolved. A measure selects a word, which has no field 0. -/
def unresolvedGuard : Lowered := guardProjection [.measure 0, .field 0]

/-- `NodropNeverReleased`'s conclusion at a node. Each release must
exclude declared nodrop. The only release allowed to lack drop is the
remaining node of a field move, listed last by `siblingReleases`. -/
def releasesAllowed (L : Lowered) (pt : Pt) : Bool :=
  match L.prog[pt.1]? with
  | some b =>
    match ((analyzeBody cells (L.pr pt.1) b).pass.ins[pt.2]?).bind id, b.nodes[pt.2]? with
    | some a, some node =>
      let c := ctxAt cells (L.pr pt.1) b pt.2
      (nodeReleases c a node.evs).1.all fun lt =>
        !cells.declaredNodrop lt.2 && (cells.drop lt.2 || node.evs.any fun e => e.operands.any fun l =>
          match l with
          | .use p .move => (siblingReleases c p).getLast? == some lt
          | _ => false)
    | _, _ => false
  | none => false

/-- `Keeper` lacks drop through its field 0, a `Ticket`. Moving that field
and destructuring it whole leaves a droppable box and an owner whose
declaration does not remove drop. -/
def shellOfKeeper : Lowered :=
  { prog := [{
      locals := [("h", "Keeper", .own), ("t", "Ticket", .own), ("n", "u64", .own)],
      nodes := [
        nd [.init "h" (.agg false 0 [lit (strct [u 7]), lit (boxed (u 1))])] [1],
        nd [.init "t" (.leaf (mv (at_ "h" [.field 0]))), .scopeExit []] [2],
        nd [.destructure (mv (B "t")) [("n", 0)] [], .scopeExit []] [3],
        nd [.scopeExit [["h", "t", "n"]]] [4],
        nd [retStatus 0] []] }] }

#guard premisesHold shellOfKeeper
#eval expectEq "shellOfKeeper: its run's exit and findings"
  (let r := checkRun shellOfKeeper; (r.exit, r.findings.take 3, r.releasedOnce)) (some 0, [], true)
#eval expectEq "shellOfKeeper: the types node 1 releases" (releaseTypes shellOfKeeper (0, 1)) ["Box<u64>", "Keeper"]
#guard !cells.drop "Keeper" && !cells.declaredNodrop "Keeper"
#guard releasesAllowed shellOfKeeper (0, 1)

/-- The sole payload of a declared nodrop enum, under its variant fact. -/
def shellOfParcel : Lowered :=
  { prog := [{
      locals := [("e", "Parcel", .own), ("b", "Box<u64>", .own)],
      nodes := [
        nd [.init "e" (.agg false 0 [lit (boxed (u 1))])] [1],
        nd [.init "b" (.leaf (mv (at_ "e" [.payload 0 0]))), .scopeExit []] [2],
        nd [.scopeExit [["e", "b"]]] [3],
        nd [retStatus 0] []] }],
    facts := [(0, .variant (B "e") 0)] }

-- A failed move leaves its root live, so the subsequent scope exit
-- also reports that the root was never consumed [PROV-6].
def checkRejectedProjection (name : String) (L : Lowered) : IO Unit :=
  expectEq name (rejectionsOf L, accepted cells L.pr L.prog)
    (["PROV-7 at node 1", "PROV-6 at node 2"], false)

#eval checkRejectedProjection "shellOfLinear" shellOfLinear
#eval checkRejectedProjection "nestedGuard" nestedGuard
#eval checkRejectedProjection "unresolvedGuard" unresolvedGuard
#eval checkRejectedProjection "shellOfParcel" shellOfParcel

-- The original counterexamples still compute forbidden release records
-- when considered without the acceptance premise.
#guard !cells.drop "Guard"
#eval expectEq "shellOfLinear: the types node 1 releases" (releaseTypes shellOfLinear (0, 1)) ["Guard"]
#guard !releasesAllowed shellOfLinear (0, 1)
#guard !releasesAllowed unresolvedGuard (0, 1)
#guard !releasesAllowed shellOfParcel (0, 1)

/-! ## Places the overlap judgment separates that select overlapping storage

`OverlapSound` and `SameOrDisjointSound` quantify over every pair of resolved
places, and the judgment is given places a resolution never forms as well.
Each instance below is a frame of a realized run, or a store, at which the
judgment says two places are disjoint, or one place, and the machine places
they select overlap, or differ, while every premise the statement takes of
the places holds. -/

/-- At the frame at point `pt`, the premises `OverlapSound` takes of `p` and
`q`: their subscripts and ranges are within `len` (`boundsHold`), and the
storage they step through has window shape (`shapedAlong`). -/
def placePremisesAt (L : Lowered) (pt : Pt) (p q : RPlace T) : Bool :=
  match stepAt L pt with
  | some (m, f, _) =>
    boundsHold cells ringVal m.store f.act p && boundsHold cells ringVal m.store f.act q &&
      shapedAlong cells ringVal m.store f.act p && shapedAlong cells ringVal m.store f.act q
  | none => false

/-- At the frame at point `pt`, the judgment says `p` and `q` are disjoint,
every fact the derivation states holds, and some machine place `p` selects
overlaps one `q` selects. -/
def disjointButOverlapAt (L : Lowered) (pt : Pt) (p q : RPlace T) : Bool :=
  match stepAt L pt with
  | some (m, f, _) =>
    judge cells (L.pr pt.1 pt.2) p q == .disjoint &&
      answersHold L f ringVal m.store &&
      (selPlaces cells ringVal m.store f.act p).any fun a =>
        (selPlaces cells ringVal m.store f.act q).any fun b => a.overlaps b
  | none => false

/-- At the frame at point `pt`, the judgment says the path `p` and a cover
anchored at `anchor` are disjoint, and some machine place `p` selects
overlaps a place the cover selects, one under a place of its anchor. -/
def coverDisjointButOverlapAt (L : Lowered) (pt : Pt) (p anchor : RPlace T) : Bool :=
  match stepAt L pt with
  | some (m, f, _) =>
    judgeLoc cells (L.pr pt.1 pt.2) (.path p) (.cover anchor (0, "x") [] false) == .disjoint &&
      (selPlaces cells ringVal m.store f.act p).any fun a =>
        (selPlaces cells ringVal m.store f.act anchor).any fun c => a.overlaps c
  | none => false

/-- At the frame at point `pt`, the judgment says `p` and `q` are one place
and they select different machine places. -/
def sameButDifferAt (L : Lowered) (pt : Pt) (p q : RPlace T) : Bool :=
  match stepAt L pt with
  | some (m, f, _) =>
    judge cells (L.pr pt.1 pt.2) p q == .same &&
      selPlaces cells ringVal m.store f.act p != selPlaces cells ringVal m.store f.act q
  | none => false

/-! ### Two reference variables that name one place

`derefAlias`, against `OverlapSound`. `r = &x` and `s = &x`. The places `r^`
and `s^` keep their referent steps, two different bindings are separated by
their roots
(`rootsApart`), and the judgment says the two are disjoint while both select
`x`. A resolved place holds no referent step [OWN-7], but the statement and
the judgment take any place. `r^` beside a cover anchored at `x` is the same
instance one function up: `separatedBefore` judges the two places cut before
the referent step, the bindings `r` and `x`, and the cover selects every
place under `x`. Roots now separate only places that hold no referent step
(`rootsApartFor`), in `judge` and in `separatedBefore`, which reads the
whole places, so the judgment says both pairs overlap. -/

/-- A box `x`, then `r = &x` and `s = &x`, at node 3 on. -/
def derefAlias : Lowered :=
  { prog := [{
      locals := [("x", "Box<u64>", .own), ("r", "Box<u64>", .ref), ("s", "Box<u64>", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.formRef "s" (B "x")] [3],
        nd [.scopeExit [["x", "r", "s"]]] [4],
        nd [retStatus 0] []] }] }

#guard premisesHold derefAlias
#guard realizedThroughout (checkRunUntil derefAlias (· == (0, 3)))
#guard placePremisesAt derefAlias (0, 3) (via "r") (via "s")
#guard !disjointButOverlapAt derefAlias (0, 3) (via "r") (via "s")
#guard !coverDisjointButOverlapAt derefAlias (0, 3) (via "r") (B "x")

/-! ### A descriptor word that is the slots

`measureSlots`, against `OverlapSound`. A measure step is separated from
every step that selects slots, but `.measure m` takes any word, and the word
`Layout.slots` is the
part every slot lies under: `w.slots` and `w[0]` overlap. A measure
separates from a step that selects slots only when that step reaches nothing
of the part it names (`StepR.clearOf`): a word before the slots, or the
boundaries of a run of segments beside a step of that run. -/

/-- The measure at the slots' word. -/
def measureSlots : RPlace T := at_ "w" [.measure Layout.slots]

#guard premisesHold (ringFrame ringTwo [.ltLen 100 (B "w")])
#guard realizedThroughout (checkRunUntil (ringFrame ringTwo [.ltLen 100 (B "w")]) (· == (0, 2)))
#guard placePremisesAt (ringFrame ringTwo [.ltLen 100 (B "w")]) (0, 2) measureSlots (ringAt 100)
#guard !disjointButOverlapAt (ringFrame ringTwo [.ltLen 100 (B "w")]) (0, 2) measureSlots (ringAt 100)

/-! ### Two subscripts of one storage that carry different types

`mixedSubscriptTypes`, against `OverlapSound`, and `mixedPartTypes`, against
`SameOrDisjointSound`. A subscript step carries its base's type, whose
subscript cell the judgment reads (`indexPair`), and the machine
selects each step's slot by its own step's cell. On a full ring of capacity 2
whose `head` is 1, `w[0]` read as a ring's subscript selects slot 1, and
`w[1]` read as a `Slots`' subscript selects slot 1 too, while the judgment
separates the two by the proved `0 != 1`. Two `filled` parts of the two types
are identical by `partPart`, so the judgment says they are one place, while
the ring's selects the slots in the order 1, 0 and the `Slots`' in the order
0, 1. Two steps that select slots and carry different base types now overlap
(`typesDiffer`). -/

/-- A full ring of capacity 2 whose `head` is 1. -/
def mixedRing : Owned := storage 2 2 1 [some (u 1), some (u 2)]

/-- The facts of the instance: the two offsets are distinct and below `len`. -/
def mixedFacts : List (Query T) := [.ne 100 101, .ltLen 100 (B "w"), .ltLen 101 (B "w")]

/-- `w[i]` read as a `Slots`' subscript. -/
def slotsSub (i : Sym) : RPlace T := at_ "w" [.index "Slots<u64>" i]

#guard premisesHold (ringFrame mixedRing mixedFacts)
#guard realizedThroughout (checkRunUntil (ringFrame mixedRing mixedFacts) (· == (0, 2)))
#guard placePremisesAt (ringFrame mixedRing mixedFacts) (0, 2) (ringAt 100) (slotsSub 101)
#guard !disjointButOverlapAt (ringFrame mixedRing mixedFacts) (0, 2) (ringAt 100) (slotsSub 101)
#guard !sameButDifferAt (ringFrame mixedRing []) (0, 2) (at_ "w" [.part "Ring<u64>" .filled])
  (at_ "w" [.part "Slots<u64>" .filled])

/-! ### What the statement needs of the references a frame holds

`dupStore` and `entryTargetFact`, against `OverlapSound`. Two facts of a
frame's store that no judgment at a node states: a reference parameter's
entry target lies outside the frame's
activation, so `rootsApart` separates it from the body's own bindings; and
the elements of a range a reference parameter holds are distinct places, so
two subscripts proved distinct and below its `len` select different
elements. Each store below breaks one of them, and the judgment says two
places are disjoint that select one place. No realized run reaches either
store: a call's activation is new, and a range's elements are the slots of
distinct offsets of a window. The frame invariant now holds both facts
(`heldWellFormed`, a conjunct of `frameAgrees`), which the statement takes,
and neither store meets it. -/

/-- The activation of the stores below. -/
def oneAct : ActId := ([], 0)

/-- The facts that hold in a store, under `ringVal`. -/
def storePr (st : Store) (q : Query T) : Bool := q.holds cells ringVal st oneAct

/-- Whether, in a store, the judgment says `p` and `q` are disjoint, both
meet `OverlapSound`'s premises, and some machine place `p` selects overlaps
one `q` selects. -/
def storeDisjointButOverlap (st : Store) (p q : RPlace T) : Bool :=
  judge cells (storePr st) p q == .disjoint &&
    boundsHold cells ringVal st oneAct p && boundsHold cells ringVal st oneAct q &&
    shapedAlong cells ringVal st oneAct p && shapedAlong cells ringVal st oneAct q &&
    (selPlaces cells ringVal st oneAct p).any fun a => (selPlaces cells ringVal st oneAct q).any a.overlaps

/-- The named constant `W`, and the entry target of the range parameter `r`
holding slot 0 of `W` twice: a target outside the activation, so that only
the range's elements break what the frame must hold. -/
def dupStore : Store :=
  let w : Place := ⟨.constant "W", []⟩
  { roots := [(.constant "W", .owned ringTwo),
      (.binding oneAct (entryName "r"), .range w.run [w.below [Layout.slots, 0], w.below [Layout.slots, 0]])],
    acts := [oneAct] }

/-- Element `i` of the range parameter `r`. -/
def paramAt (i : Sym) : RPlace T := ⟨.refParam "r", [.index "Range<u64>" i]⟩

/-- `x`, and the entry target of the parameter `r` being `x`. -/
def entryTargetFact : Store :=
  { roots := [(.binding oneAct "x", .owned (boxed (u 1))),
      (.binding oneAct (entryName "r"), .ref (Place.binding oneAct "x"))],
    acts := [oneAct] }

#guard storeDisjointButOverlap dupStore (paramAt 100) (paramAt 101)
#guard storeDisjointButOverlap entryTargetFact ⟨.refParam "r", []⟩ (B "x")
#guard !heldWellFormed dupStore oneAct && passedRefsOutside dupStore oneAct
#guard !heldWellFormed entryTargetFact oneAct && rangesWellFormed entryTargetFact

/-! ### Ranges formed over a slot map that is not injective

`nonInjectiveRange` and `allOverEntries`. The elements of a range a formation
selects are distinct only where the slot map of the type it steps over is
injective. `keyCells` gives `Keys<u64>` a
range kind and a slot map that sends every offset to slot 0, so the accepted
formation `&w[0..2]` selects slot 0 twice; and `entryCells` gives
`Entries<u64>` no range kind and the same slot map, where the accepted
formation `&e.all` selects slot 0 twice. The cells a run is realized under
are lawful (`LawfulCells`, a conjunct of `RealizesProgram`): distinct offsets
below the capacity of a type with an element type select distinct slots, and a
type whose row gives a range kind, is paged or is a run of segments declares
its slot map injective. `keyCells` breaks both, and `entryCells` the first.
The judgments do not rest on that law where a type declares no injective slot
map: a segment index or `all` is formed only
over a run of segments, and a page selection only over paged storage
(`selectorRejection`), so the formation over `Entries<u64>` is REF-4's
rejection. -/

/-- A slot map that sends every offset to slot 0. -/
def oneSlot : Subscript := { injective := false, reads := false, slot := fun _ _ _ => 0 }

/-- The fixtures' cells, with `Keys<u64>` a window of `u64` with a range kind
and `oneSlot`. -/
def keyCells : TypeCells T :=
  { cells with
    subscript := fun t => if t == "Keys<u64>" then oneSlot else subscriptOf t,
    elem := fun t => if t == "Keys<u64>" then some "u64" else cells.elem t,
    window := fun t => if t == "Keys<u64>" then true else cells.window t,
    rangeKind := fun t => if t == "Keys<u64>" then some .contiguous else cells.rangeKind t }

/-- The fixtures' cells, with `Entries<u64>` a window of `u64` with no range
kind and `oneSlot`. -/
def entryCells : TypeCells T :=
  { cells with
    subscript := fun t => if t == "Entries<u64>" then oneSlot else subscriptOf t,
    elem := fun t => if t == "Entries<u64>" then some "u64" else cells.elem t,
    window := fun t => if t == "Entries<u64>" then true else cells.window t }

/-- A window of length 2 and capacity 2 under `oneSlot`: slot 0 holds a
value and slot 1 none. -/
def oneSlotTwo : Owned := storage 2 2 0 [some (u 1), none]

/-- `w : Keys<u64>`, then `r = &w[a..b]` with `a = 0` and `b = 2`. -/
def nonInjectiveRange : Lowered :=
  { prog := [{
      locals := [("w", "Keys<u64>", .own), ("a", "u64", .own), ("b", "u64", .own), ("r", "Keys<u64>", .ref)],
      syms := [(100, "a"), (102, "b")],
      nodes := [
        nd [.init "w" (.leaf (lit oneSlotTwo))] [1],
        nd [.init "a" (.leaf (lit (u 0))), .init "b" (.leaf (lit (u 2)))] [2],
        nd [.formRange "r" (B "w") 100 102] [3],
        nd [.scopeExit [["w", "a", "b", "r"]]] [4],
        nd [retStatus 0] []] }],
    facts := [(0, .le 100 102), (0, .leLen 102 (B "w"))] }

/-- `e : Entries<u64>`, then `r = &e.all`. -/
def allOverEntries : Lowered :=
  { prog := [{
      locals := [("e", "Entries<u64>", .own), ("r", "Entries<u64>", .ref)],
      nodes := [
        nd [.init "e" (.leaf (lit oneSlotTwo))] [1],
        nd [.formRef "r" (at_ "e" [.segAll "Entries<u64>"])] [2],
        nd [.scopeExit [["e", "r"]]] [3],
        nd [retStatus 0] []] }] }

/-- A store holding `x : t` as `oneSlotTwo`. -/
def oneSlotStore (x : String) : Store :=
  { roots := [(.binding oneAct x, .owned oneSlotTwo)], acts := [oneAct] }

/-- Whether a place selects two elements that are one place. -/
def selectsTwice (tc : TypeCells T) (st : Store) (p : RPlace T) : Bool :=
  match selPlaces tc ringVal st oneAct p with
  | [a, b] => a == b
  | _ => false

#guard accepted keyCells nonInjectiveRange.pr nonInjectiveRange.prog
#guard selectsTwice keyCells (oneSlotStore "w") (at_ "w" [.range "Keys<u64>" 100 102])
#guard (keyCells.rangeKind "Keys<u64>").isSome && !(keyCells.subscript "Keys<u64>").injective
#guard selectsTwice entryCells (oneSlotStore "e") (at_ "e" [.segAll "Entries<u64>"])

/-- Whether the checker refuses a program, and only by REF-4's rule. -/
def refusedByRef4 (tc : TypeCells T) (L : Lowered) : Bool :=
  let rs := checkOwnership tc L.pr L.prog
  !rs.isEmpty && rs.all (·.rule == "REF-4")

/-- `w : t`, then `r = &w` through one step, `k` holding 0. -/
def selectorForm (t : T) (step : StepR T) : Lowered :=
  { prog := [{
      locals := [("w", t, .own), ("k", "u64", .own), ("r", t, .ref)],
      syms := [(100, "k")],
      nodes := [
        nd [.init "w" (.leaf (lit oneSlotTwo)), .init "k" (.leaf (lit (u 0)))] [1],
        nd [.formRef "r" (at_ "w" [step])] [2],
        nd [.scopeExit [["w", "k", "r"]]] [3],
        nd [retStatus 0] []] }] }

/-- Whether the checker accepts `selectorForm t step` under cells `tc`. -/
def selectorAccepted (tc : TypeCells T) (t : T) (step : StepR T) : Bool :=
  accepted tc (selectorForm t step).pr (selectorForm t step).prog

/-- The fixtures' cells, with `Slots<u64>` a run of segments. -/
def segCells : TypeCells T := { cells with segmented := fun t => t == "Slots<u64>" }

/- REF-4's formation check: a page selection over the paged `Paged<u64>` and,
under `segCells`, `all` and a segment index over `Slots<u64>` are accepted;
over `Slots<u64>` under the fixtures' cells, which give it no page size and
no segments, each is refused by REF-4, as `allOverEntries` is. -/
#guard refusedByRef4 entryCells allOverEntries
#guard selectorAccepted cells "Paged<u64>" (.page "Paged<u64>" 100)
#guard selectorAccepted segCells "Slots<u64>" (.segAll "Slots<u64>")
#guard selectorAccepted segCells "Slots<u64>" (.segment "Slots<u64>" 100)
#guard refusedByRef4 cells (selectorForm "Slots<u64>" (.page "Slots<u64>" 100))
#guard refusedByRef4 cells (selectorForm "Slots<u64>" (.segAll "Slots<u64>"))
#guard refusedByRef4 cells (selectorForm "Slots<u64>" (.segment "Slots<u64>" 100))

/-! ### Slot steps of a type whose slot map is not injective

`nonInjectiveSteps`, against `OverlapSound`. Two index steps separate only on
a base whose subscript cell is injective (`indexPair`), but two range steps,
an index beside a range, two pages and a window's parts separate by their
offsets alone, and the elements an earlier step selected are distinct only
where that step's type is injective. The instance is under `entryCells`,
where `Entries<u64>`, whose slot map sends every offset to slot 0, has no
range kind, no page size and no segments and declares its cell not injective,
and every other type keeps the fixtures' injective cell. Lawful cells
(`LawfulCells`) give no type with an element type such a map; the judgment
reads what the cell declares, so it says these pairs overlap under these
cells too. There `e[0..1]` and `e[1..2]` are proved apart and both select slot 0;
and below the one range `e[0..2]`, whose two elements are slot 0, the
subscripts `0` and `1`, carrying the injective `Slots<u64>`, are proved
distinct and select slot 0 both. Each pair meets `boundsHold` and
`shapedAlong`. Two steps that select slots now overlap unless their type's
cell is injective and so is that of every step before them that selected
elements (`injectiveIn`, `elemsDistinct`), so the judgment says both pairs
overlap. -/

/-- Whether, in a store under cells `tc`, the judgment says `p` and `q` are
disjoint, both meet `OverlapSound`'s premises, and some machine place `p`
selects overlaps one `q` selects. -/
def cellsDisjointButOverlap (tc : TypeCells T) (st : Store) (p q : RPlace T) : Bool :=
  let pr := fun (x : Query T) => x.holds tc ringVal st oneAct
  judge tc pr p q == .disjoint && boundsHold tc ringVal st oneAct p && boundsHold tc ringVal st oneAct q &&
    shapedAlong tc ringVal st oneAct p && shapedAlong tc ringVal st oneAct q &&
    (selPlaces tc ringVal st oneAct p).any fun a => (selPlaces tc ringVal st oneAct q).any a.overlaps

/-- Element `i` of the range `e[0..2]` over `Entries<u64>`, read as a `Slots`'
subscript. -/
def entryElem (i : Sym) : RPlace T := at_ "e" [.range "Entries<u64>" 100 102, .index "Slots<u64>" i]

#guard !cellsDisjointButOverlap entryCells (oneSlotStore "e") (at_ "e" [.range "Entries<u64>" 100 101])
  (at_ "e" [.range "Entries<u64>" 101 102])
#guard !cellsDisjointButOverlap entryCells (oneSlotStore "e") (entryElem 100) (entryElem 101)
#guard (entryCells.rangeKind "Entries<u64>").isNone && entryCells.pageSize "Entries<u64>" == 0 &&
  !entryCells.segmented "Entries<u64>" && !(entryCells.subscript "Entries<u64>").injective

/-! ## Owners a step or a graph loses

`ReleasedExactlyOnce`. Realization judges what a step accesses and the
shapes of the values it leaves, not which values it writes, and a return
releases nothing: the construct table puts the scope exits before it. In
`droppedHandle` the initialization of the ring `r` writes a ring of `len` 1
whose one slot holds the second handle, and the first handle, which `slots`
gave up, is in no value: the ring is of `Ring<Shared>`'s shape. In
`returnLiveBox` and `returnLiveHandle` the entry returns with a box or a
handle live, which no rule refuses, and the return leaves it in the
activation. In `overwrittenHandle` the second sharing writes its handle over
the live binding that holds the first, and in `overwrittenByCall` a callee's
return does. Every step realizes its node and every premise holds; each run
ends with a status that holds no handle, and the first object's handle is
never ended, or, in `returnLiveBox`, the return's step leaves a binding that
owns an allocation. The statement now takes premises part L2's construct
table owes: its rows keep the handles the store holds (`RowsKeepHandles`),
which `droppedHandle`'s ring initialization does not, and its graphs leave no
owner to a return (`programReleasesOwners`), which `returnLiveBox` and
`returnLiveHandle` do not. Realization now also checks that an
initialization writes its source's value (`writesMatchSources`), which
refuses `droppedHandle`'s step as well. That a control's result, other than
an update's, lands on a place that owns nothing is now part of the program's
form (`resultsLandDead` in `programFormed`), which the frame invariant reads
too and which
`overwrittenHandle` and `overwrittenByCall` do not have. -/

/-- `ringRelease false` with the ring's initialization writing a ring of
`len` 1 that holds only the second handle. -/
def droppedHandle : Lowered :=
  { (ringRelease false).low with
    patch := [((0, 3), patchRow (fun _ v =>
      match v with
      | .owned _ => .owned (storage 1 2 1 [none, some (.handle ([], 1))])
      | v => v) id)] }

/-- `b: Box<u64>` initialized, then the entry returns. -/
def returnLiveBox : Lowered :=
  { prog := [{
      locals := [("b", "Box<u64>", .own)],
      nodes := [
        nd [.init "b" (.leaf (lit (boxed (u 1))))] [1],
        nd [retStatus 0] []] }] }

/-- `x` shares an object, then the entry returns. -/
def returnLiveHandle : Lowered :=
  { prog := [{
      locals := [("x", "Shared", .own)],
      nodes := [
        nd [.share "x" (.leaf (lit (u 0))) "u64"] [1],
        nd [retStatus 0] []] }] }

/-- `x` shares one object, then another, and leaves scope. -/
def overwrittenHandle : Lowered :=
  { prog := [{
      locals := [("x", "Shared", .own)],
      nodes := [
        nd [.share "x" (.leaf (lit (u 0))) "u64"] [1],
        nd [.share "x" (.leaf (lit (u 0))) "u64"] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] }] }

/-- `x` shares an object, then `x = make()`, where `make` shares another and
returns its handle. -/
def overwrittenByCall : Lowered :=
  { prog := [{
      locals := [("x", "Shared", .own)],
      nodes := [
        nd [.share "x" (.leaf (lit (u 0))) "u64"] [1],
        nd [.call 1 [] [] (some "x") false] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
    { locals := [("y", "Shared", .own)], result := some "Shared",
      nodes := [
        nd [.share "y" (.leaf (lit (u 0))) "u64"] [1],
        nd [.ret (some (.leaf (mv (B "y")))) none] []] }] }

/-- Whether a run ends with status 0, a status holding no handle, and the
handle of object `o` given once and never ended: `ReleasedExactlyOnce`'s
count at the end fails. -/
def handleLost (L : Lowered) (o : ObjId) : Bool :=
  let r := checkRun L
  r.exit == some 0 && (r.machine.ended.map fun h => h.handleList.isEmpty) == some true &&
    handlesGiven r.machine.trace o == 1 && handlesEnded r.machine.trace o == 0

/-- `handleLost`, with every step realizing its node. -/
def handleNeverEnded (L : Lowered) (o : ObjId) : Bool :=
  realizedThroughout (checkRun L) && handleLost L o

-- The ring's initialization writes another value than its source's, which
-- realization now refuses at that step (`writesMatchSources`); the run still
-- loses the handle.
#guard premisesHold droppedHandle
#guard firstUnrealized droppedHandle == some "function 0 node 3: what it writes"
#guard handleLost droppedHandle ([], 0)
#guard ((checkRun droppedHandle).of "ReleasedExactlyOnce").isEmpty
#guard premisesHold returnLiveBox
#guard realizedThroughout (checkRun returnLiveBox) && (checkRun returnLiveBox).exit == some 0
#eval expectEq "returnLiveBox's owners lost" ((checkRun returnLiveBox).of "ReleasedExactlyOnce")
  ["function 0 node 1: a return leaves an owner in its activation"]
#guard premisesHold returnLiveHandle
#guard handleNeverEnded returnLiveHandle ([], 0)
#guard handleNeverEnded overwrittenHandle ([], 0)
#guard ((checkRun overwrittenHandle).of "ReleasedExactlyOnce").isEmpty
#guard handleNeverEnded overwrittenByCall ([], 0)
#guard ((checkRun overwrittenByCall).of "ReleasedExactlyOnce").isEmpty
#eval expectEq "droppedHandle's steps that drop or make a handle" ((checkRun droppedHandle).of "RowsKeepHandles")
  ["function 0 node 3"]
#guard programReleasesOwners cells droppedHandle.pr droppedHandle.prog
#guard !programReleasesOwners cells returnLiveBox.pr returnLiveBox.prog && stepPremisesHold returnLiveBox
#guard !programReleasesOwners cells returnLiveHandle.pr returnLiveHandle.prog && stepPremisesHold returnLiveHandle
#guard firstPremisesHold overwrittenHandle && scopesClosed cells overwrittenHandle.pr overwrittenHandle.prog &&
  !resultsLandDead cells overwrittenHandle.pr overwrittenHandle.prog &&
  programReleasesOwners cells overwrittenHandle.pr overwrittenHandle.prog && stepPremisesHold overwrittenHandle
#guard firstPremisesHold overwrittenByCall && scopesClosed cells overwrittenByCall.pr overwrittenByCall.prog &&
  !resultsLandDead cells overwrittenByCall.pr overwrittenByCall.prog &&
  programReleasesOwners cells overwrittenByCall.pr overwrittenByCall.prog && stepPremisesHold overwrittenByCall
#eval expectNone "accepted cases whose graph leaves an owner to a return"
  (acceptedRuns.filterMap fun (n, c, _) => if programReleasesOwners cells c.low.pr c.low.prog then none else some n)

/-! ## A call binding two handles to the same parameter name

The caller gives up two different handles. The row carries both to the
call, but binding its arguments writes the same root twice. The callee
leaves the scope of that binding and returns. Check the count as soon as
the callee starts, and the first object's ends after the entry returns.
There are no reference parameters, captured symbols or named constants.
The two creations hold scalars and the only scope release walks a handle. -/

def passTwoHandles (second : String) : Lowered :=
  { prog := [{
      locals := [("x", "Shared", .own), ("y", "Shared", .own)],
      nodes := [
        nd [.share "x" (.leaf (lit (u 0))) "u64"] [1],
        nd [.share "y" (.leaf (lit (u 1))) "u64"] [2],
        nd [.call 1 [.own (mv (B "x")), .own (mv (B "y"))] [] none false] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Shared", .own), (second, "Shared", .own)],
      nodes := [nd [.scopeExit [["p", second].eraseDups]] [1], nd [retUnit] []] }] }

def repeatedHandleParam : Lowered := passTwoHandles "p"

#guard missesOnly repeatedHandleParam ["namesFormed"]
#guard repeatedHandleParam.prog.all fun b =>
  ((b.params ++ b.locals).map (·.1) ++ b.syms.map (·.2) ++ b.nodes.flatMap (·.evs.flatMap Ev.names)).all
    fun x => !machineName x
#guard programReleasesOwners cells repeatedHandleParam.pr repeatedHandleParam.prog
#guard stepPremisesHold repeatedHandleParam
#eval expectEq "repeatedHandleParam findings" (checkRun repeatedHandleParam).findings []
#guard (checkRun repeatedHandleParam).exit == some 0
#eval show IO Unit from do
  let m := (checkRunUntil repeatedHandleParam (· == (1, 0))).machine
  let o : ObjId := ([], 0)
  expectEq "first object at call entry" ((m.obj? o).map fun ob => (ob.live, ob.handles)) (some (true, 1))
  expectEq "first object's handles lost at call entry" (handlesHeld m o) 0
#guard handleNeverEnded repeatedHandleParam ([], 0)

#eval show IO Unit from do
  let L := passTwoHandles "q"
  let m := (checkRunUntil L (· == (1, 0))).machine
  let r := checkRun L
  expectEq "distinct parameter premises" (premisesHold L && programReleasesOwners cells L.pr L.prog) true
  expectEq "distinct parameter run" (r.findings, r.exit) ([], some 0)
  for o in [(([], 0) : ObjId), ([], 1)] do
    expectEq "distinct parameter at entry" ((m.obj? o).map (·.handles), handlesHeld m o) (some 1, 1)
    expectEq "distinct parameter at exit" (handlesGiven r.machine.trace o, handlesEnded r.machine.trace o) (1, 1)

/-! ## A type marked both primitive and handle

Use the two steps of `returnLiveHandle` unchanged. Marking `Shared` as
primitive changes neither the subscript laws nor the creation's walk on
`u64`. Check each row against these cells, including the value left in
`x` when the entry returns. [TYPE-12] gives these two properties to
disjoint rows. -/

def primitiveHandleCells : TypeCells T :=
  { cells with primitive := fun t => t == "Shared" || cells.primitive t }

#guard
  let L := returnLiveHandle
  let tc := primitiveHandleCells
  accepted tc L.pr L.prog && programFormed tc L.pr L.prog && programArgsApart tc L.pr L.prog &&
    callsTyped tc L.prog && tailArgsFromParams tc L.pr L.prog && rowsCover tc L.pr L.prog &&
    writesFromRows L.prog && refArgsApart tc L.pr L.prog && namesFormed L.prog &&
    constantsHeld tc L.prog (Machine.start L).store &&
    programReleasesOwners tc L.pr L.prog
#guard [0, 1].all fun j =>
  let L := returnLiveHandle
  match stepAt L (0, j) with
  | some (m, f, res) =>
    stepRealizes primitiveHandleCells (valOf [] f.act) L.prog { node := fun p => some p } L.pr 0 j m.store f.act
      (stepStoreBefore L m) ((rootFrame m).map (·.1.frames) |>.getD []) res
  | none => false
#guard fitsTy primitiveHandleCells "Shared" (.handle ([], 0))
#eval expectEq "owner left at return under primitiveHandleCells"
  (match stepAt returnLiveHandle (0, 1) with
   | some (_, f, .ok store _ (.ret _)) => (store.root? (.binding f.act "x")).map Held.releaseWork
   | _ => none) (some true)
#guard OwnFixture.rows.all fun r => !(cells.primitive r.name && cells.handle r.name)

example : ¬ LawfulCells primitiveHandleCells := by
  intro h
  have disjoint : ∀ t, primitiveHandleCells.primitive t = true → primitiveHandleCells.handle t = false := by
    exact fun t ht => (h.2.2.2.2.2.1 t ht).1
  have impossible : true = false := disjoint "Shared" (by decide)
  contradiction

/-! ## A release walk compared at one value only

A check of a premise, not an instance. `r` holds a box and the handle of `h`;
`taken = move r.0` consumes `r` and leaves its handle part and its remaining
node, which the node's scope exit releases, the part first. The walk the exit
carries for `r` is the derived walk of `BoxHandle` at every value that holds
a handle, which the value `r` holds after the row does, so the step realizes
its node (`releasesMatch` compares the walk there); at the emptied node the
release meets, the walk ends the handle of `g`, which no value gave up. The
later release of `g`'s binding is the end of a handle of an object that has
none, and the run is stuck. The statement takes scope exits whose walks are
their types' derived walks as functions (`ExitsWalkTheirType`), which this
exit's is not. -/

/-- The walk `w` where the derived walk of `BoxHandle` ends a handle, and the
handle of object `([], 0)` where it ends none. -/
def walkOrFirst (w : Owned → List ObjId) (v : Owned) : List ObjId :=
  match releaseWalk cells "BoxHandle" v with
  | [] => [([], 0)]
  | _ => w v

/-- `g` and `h` share objects, `r` holds a box and `h`'s handle, and
`taken = move r.0`, whose exit carries `walkOrFirst` for `r`. -/
def walkOnShell : Lowered :=
  { prog := [{
      locals := [("g", "Shared", .own), ("h", "Shared", .own), ("r", "BoxHandle", .own),
        ("taken", "Box<u64>", .own)],
      nodes := [
        nd [.share "g" (.leaf (lit (u 0))) "u64"] [1],
        nd [.share "h" (.leaf (lit (u 0))) "u64"] [2],
        nd [.init "r" (.agg false 0 [lit (boxed (u 1)), mv (B "h")])] [3],
        nd [.init "taken" (.leaf (mv (at_ "r" [.field 0]))), .scopeExit []] [4],
        nd [.scopeExit [["g", "h", "r", "taken"]]] [5],
        nd [retStatus 0] []] }],
    patch := [((0, 3), patchRow (fun _ v => v) fun c =>
      match c with
      | .scopeExit ends rel n =>
        .scopeExit ends (rel.map fun (q, w) => if q == Place.binding ([], 0) "r" then (q, walkOrFirst w) else (q, w)) n
      | c => c)] }

#guard premisesHold walkOnShell
#guard realizedThroughout (checkRun walkOnShell)
#guard (checkRun walkOnShell).stuck walkOnShell
#eval expectEq "walkOnShell's handle ends" (checkRun walkOnShell).handleEnds [([], 1), ([], 0)]
#eval expectEq "walkOnShell's exits whose walks are not their types'" ((checkRun walkOnShell).of "ExitsWalkTheirType")
  ["function 0 node 3"]
#guard ((checkRun walkOnShell).of "RowsKeepHandles").isEmpty

/-! ### A pending release inside an atomic statement

The statement holds one handle of the object [EXEC-2]. Moving the original
handle into `r` and taking the box leaves just that handle in the sibling
field. The exit releases the field before the remaining owner. Compare the
derived walk with the same change of walk as in `walkOnShell` at node 3.
The latter also ends the statement's handle when it reaches the empty owner.
The binding `v` still names the state at the entry to node 4 [SHARE-2].
The object a strand's atomic statement holds or has begun on lives at every
machine of a realized run whose rows keep the handles and their types, whose
literals hold none, whose waiting is formed and whose states' contents fit
(`StatementObjectsLive`, `reached_of_realizes`),
which this lowering and `twice` below break at the end of life, before the
statement completes. The step after the state release fails its check of the
open state too, as the statement's state is gone at its row's end
(`openStateFit`). -/

private def atomicShell : Lowered := { prog := [{
  locals := [("h", "Shared", .own), ("v", "u64", .ref), ("r", "BoxHandle", .own),
    ("taken", "Box<u64>", .own)],
  nodes := [
    nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
    nd [.atomicBegin "v" (B "h") []] [2],
    nd [.init "r" (.agg false 0 [lit (boxed (u 1)), mv (B "h")])] [3],
    nd [.init "taken" (.leaf (mv (at_ "r" [.field 0]))), .scopeExit []] [4],
    nd [.atomicEnd "v"] [5],
    nd [.scopeExit [["v"]]] [6],
    nd [.scopeExit [["h", "r", "taken"]]] [7],
    nd [retStatus 0] []] }] }

private def earlyEnd : Lowered := { atomicShell with patch := walkOnShell.patch }

-- Follow the exit, both releases and the end of life.
-- Check the source of the state release with the empty target map (only
-- an exact path), then take that single pending step [REF-2]. Neither
-- machine checked begins a statement, so the checks read no creation.
private def stateRelease (L : Lowered) (j : Nat) : Option (Bool × Bool × Bool × Bool) := do
  let start := (checkRunUntil L (· == (0, j))).machine
  let exit ← stepBy L {} start []
  let first ← stepBy L {} exit []
  let second ← stepBy L {} first []
  let m ← stepBy L {} second []
  let someBody ← L.prog[0]?
  let a ← ((analyzeBody cells (L.pr 0) someBody).pass.ins[j + 1]?).bind id
  let [st] := m.strands | none
  let [f] := st.frames | none
  let [.release p _] := st.pending | none
  guard (m.record && m.ended.isNone && st.id == [] && st.holding == [([], 0)] &&
    f.point == (0, j + 1) && p == ⟨.state ([], 0), []⟩ &&
    a.holders.any fun h => h.name == "v" && h.invalid.isNone)
  let r := Root.binding f.act "v"
  guard (m.store.root? r == some (.ref p) && refValid m.trace r)
  let rt := stackRootTy L.prog { node := some } st.frames m.store
  let shared := targetsShared cells (valOf [] f.act) m.store rt someBody f.act (fun _ => none) a
  let m' ← stepBy L {} m []
  guard (m'.ended.isNone && (m'.store.root? p.root).isNone)
  return ((machineChecks cells L [] m []).isEmpty, shared, refValid m'.trace r,
    ((machineChecks cells L [] m' []).filter (·.1 == "FrameAgrees")).isEmpty)

#guard premisesHold atomicShell && stepPremisesHold atomicShell
#guard (checkRun atomicShell).exit == some 0 && (checkRun atomicShell).findings.isEmpty
#guard premisesHold earlyEnd
-- The step after the state release is the only one the run's checks refuse
-- under `realizes`: the open statement's state is gone at the end of its row
-- (`openStateFit`).
#eval expectEq "earlyEnd's unrealized step" ((checkRun earlyEnd).of "realizes")
  ["function 0 node 4: open state"]
#guard fitAloneRefuses earlyEnd (0, 4) "openStateFit"
#guard ((checkRun earlyEnd).of "RowsKeepHandles").isEmpty
#eval expectEq "earlyEnd's walk mismatch" ((checkRun earlyEnd).of "ExitsWalkTheirType")
  ["function 0 node 3"]
#eval expectEq "agreement, sharing, then validity and agreement after release" (stateRelease earlyEnd 3)
  (some (true, true, false, false))

namespace OwedExamples

-- Both handles are released with the exact derived walk. Change just
-- which object's handle moving k writes into u.
private def two : Lowered := { prog := [{
  locals := [("h", "Shared", .own), ("k", "Shared", .own), ("v", "u64", .ref), ("u", "Shared", .own)],
  nodes := [
    nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
    nd [.share "k" (.leaf (lit (u 1))) "u64"] [2],
    nd [.atomicBegin "v" (B "h") []] [3],
    nd [.init "u" (.leaf (mv (B "k")))] [4],
    nd [.scopeExit [["h", "k", "u"]]] [5],
    nd [.atomicEnd "v"] [6],
    nd [.scopeExit [["v"]]] [7],
    nd [retStatus 0] []] }] }

private def twice : Lowered := { two with
  patch := [((0, 3), patchRow (fun _ _ => .owned (.handle ([], 0))) id)] }

#guard premisesHold two && stepPremisesHold two
#guard (checkRun two).exit == some 0 && (checkRun two).findings.isEmpty
#guard premisesHold twice
-- The move writes `u` another handle than the one it reads, which
-- realization refuses at that step (`writesMatchSources`).
#eval expectEq "twice's unrealized steps" ((checkRun twice).of "realizes")
  ["function 0 node 3: what it writes", "function 0 node 5: open state"]
#guard ((checkRun twice).of "ExitsWalkTheirType").isEmpty
#eval expectEq "only the move writes the wrong handle" ((checkRun twice).of "RowsKeepHandles")
  ["function 0 node 3"]

#eval expectEq "unchanged walks, only the row differs" (stateRelease twice 4) (some (true, true, false, false))

/-! ### A state release after which no row runs

`earlyEnd` and `twice` fail at the row after the state release, where the
open statement's state is checked at the row's end (`openStateFit`). In
`thrice` two moves write the handle of `h`'s object, so the exit ends that
object's handles three times. The second end is the last. The object's end of
life and its state's release come before the third end [EXEC-2], whose release
is stuck. No row runs once the state is gone, and the pending state release
still ends agreement. `three` is the control. -/

private def three : Lowered := { prog := [{
  locals := [("h", "Shared", .own), ("k", "Shared", .own), ("n", "Shared", .own), ("v", "u64", .ref),
    ("u", "Shared", .own), ("w", "Shared", .own)],
  nodes := [
    nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
    nd [.share "k" (.leaf (lit (u 1))) "u64"] [2],
    nd [.share "n" (.leaf (lit (u 2))) "u64"] [3],
    nd [.atomicBegin "v" (B "h") []] [4],
    nd [.init "u" (.leaf (mv (B "k")))] [5],
    nd [.init "w" (.leaf (mv (B "n")))] [6],
    nd [.scopeExit [["h", "k", "n", "u", "w"]]] [7],
    nd [.atomicEnd "v"] [8],
    nd [.scopeExit [["v"]]] [9],
    nd [retStatus 0] []] }] }

private def thrice : Lowered := { three with
  patch := [((0, 4), patchRow (fun _ _ => .owned (.handle ([], 0))) id),
    ((0, 5), patchRow (fun _ _ => .owned (.handle ([], 0))) id)] }

/-- The first machine from `m`, within `n` steps of its one strand, whose
strand owes the release of an object's state next. -/
private def toStateRelease (L : Lowered) : Nat → Machine Pt → Option (Machine Pt)
  | 0, _ => none
  | n + 1, m =>
    match m.strands with
    | [st] =>
      match st.pending with
      | .release ⟨.state _, []⟩ _ :: _ => some m
      | _ => (stepBy L {} m []).bind (toStateRelease L n)
    | _ => none

-- As `stateRelease`, from the machine whose next step releases the state;
-- last, whether the strand still owes a step after that release and that
-- step is stuck.
private def stuckRelease (L : Lowered) (j : Nat) : Option (Bool × Bool × Bool × Bool × Bool) := do
  let start := (checkRunUntil L (· == (0, j))).machine
  let m ← (stepBy L {} start []).bind (toStateRelease L 8)
  let someBody ← L.prog[0]?
  let a ← ((analyzeBody cells (L.pr 0) someBody).pass.ins[j + 1]?).bind id
  let [st] := m.strands | none
  let [f] := st.frames | none
  let .release p _ :: _ := st.pending | none
  guard (m.record && m.ended.isNone && st.id == [] && st.holding == [([], 0)] &&
    f.point == (0, j + 1) && p == ⟨.state ([], 0), []⟩ &&
    a.holders.any fun h => h.name == "v" && h.invalid.isNone)
  let r := Root.binding f.act "v"
  guard (m.store.root? r == some (.ref p) && refValid m.trace r)
  let rt := stackRootTy L.prog { node := some } st.frames m.store
  let shared := targetsShared cells (valOf [] f.act) m.store rt someBody f.act (fun _ => none) a
  let m' ← stepBy L {} m []
  guard (m'.ended.isNone && (m'.store.root? p.root).isNone)
  let [st'] := m'.strands | none
  let stuck := match stepStrand L {} m' [] with
    | .stop (.stuck _) => true
    | _ => false
  return ((machineChecks cells L [] m []).isEmpty, shared, refValid m'.trace r,
    ((machineChecks cells L [] m' []).filter (·.1.startsWith "FrameAgrees")).isEmpty,
    !st'.pending.isEmpty && stuck)

#guard premisesHold three && stepPremisesHold three
#eval expectEq "three's run" ((checkRun three).exit, (checkRun three).findings.map fun (k, w) => k ++ ": " ++ w)
  (some 0, ([] : List String))
#eval expectEq "thrice's premises and stop" [premisesHold thrice, (checkRun thrice).stuck thrice] [true, true]
#eval expectEq "thrice's unrealized steps: the moves that write another handle"
  ((checkRun thrice).of "realizes") ["function 0 node 4: what it writes", "function 0 node 5: what it writes"]
#eval expectEq "the moves write the wrong handle" ((checkRun thrice).of "RowsKeepHandles")
  ["function 0 node 4", "function 0 node 5"]
#eval expectEq "agreement, sharing, then validity, agreement and a stuck owed step after release"
  (stuckRelease thrice 6) (some (true, true, false, false, true))

/-- The walk of every interleaving of `L` under the empty environment, with
`test` at each machine and no test at an end; false also where an
interleaving takes 40 steps. -/
private def walkTesting (test : Machine Pt → Bool) (L : Lowered) : Bool :=
  walk L ({} : Env).unordered test (fun _ _ => ()) (fun _ _ => true) 40 () (Machine.start L)

-- With no test every walk is true, so 40 steps bound each execution.
#eval expectEq "every walk ends within its bound"
  ([atomicShell, earlyEnd, two, twice, three, thrice, atomicG].map (walkTesting fun _ => true))
  [true, true, true, true, true, true, true]

-- The liveness premise is false of the three faulty lowerings and true of
-- the three controls and of `atomicG`, whose completion ends the statement's
-- last handle, ended machines included.
#eval expectEq "the objects of unfinished statements live"
  ([atomicShell, earlyEnd, two, twice, three, thrice, atomicG].map (walkTesting statementObjectsLiveB))
  [true, false, true, false, true, false, true]

/-- Along the steps `stateRelease` takes from node `j` (the exit, both
releases and the end of life), the liveness test at each machine, and
whether after the end of life the strand still holds the object, which lived
before that step and no longer lives. -/
private def liveAlong (L : Lowered) (j : Nat) : Option (List Bool × Bool) := do
  let start := (checkRunUntil L (· == (0, j))).machine
  let exit ← stepBy L {} start []
  let first ← stepBy L {} exit []
  let second ← stepBy L {} first []
  let dead ← stepBy L {} second []
  let [st] := dead.strands | none
  let o : ObjId := ([], 0)
  let before ← second.obj? o
  let after ← dead.obj? o
  return ([start, exit, first, second, dead].map statementObjectsLiveB,
    st.holding == [o] && before.live && !after.live)

#eval expectEq "live up to the end of life, held after it"
  [liveAlong earlyEnd 3, liveAlong twice 4] (List.replicate 2 (some ([true, true, true, true, false], true)))

end OwedExamples

/-! ## Owners a graph's scopes lose

`ReleasedExactlyOnce` with its premises. The judgment agrees liveness at a
join only for the bindings in scope in every predecessor (`joinLive`), at a
loop head only for those in scope where the loop is entered
(`loopAgreement`), and judges nothing at a transfer; the construct table
closes a binding's scope before the edge that leaves it. In `joinScope` the
box `x` is in scope on one arm of a branch only, so it is out of scope after
the join and its scope exit does not release it; in `backedgeScope` the box
`b`, bound in a loop's body, is live on the backedge and out of scope after
the loop; in `transferLocal` the box `spare` is live at a self transfer and
out of scope in the next iteration. In `argAtReturn` a self-tail call's
argument temporary, which only its transfer consumes, holds a box at a
return in the same node. Every step realizes its node and every premise
holds; a scope exit ends a box it does not release, or a return leaves one
in its activation. The program's form now has scopes agree where edges meet
(`scopesClosed` in `programFormed`), which the frame invariant reads too and
the first three graphs do not have, and `programReleasesOwners` has every
self-tail call followed by its transfer (`tailCallsTransfer`), which
`argAtReturn` does not. The node's form now has only scope exits come after a
self-tail call (`tailCallEnds`) [FN-10], so `argAtReturn`'s return node is not
formed either, and its other premises hold. -/

/-- `x` initialized on the branch's first arm only, then the arms join. -/
def joinScope : Lowered :=
  { prog := [{
      locals := [("cond", "bool", .own), ("x", "Box<u64>", .own)],
      nodes := [
        nd [.init "cond" (.leaf (lit (bool true)))] [1],
        nd [.branch (B "cond")] [2, 3],
        nd [.init "x" (.leaf (lit (boxed (u 1))))] [4],
        nd [] [4],
        nd [.scopeExit [["cond", "x"]]] [5],
        nd [retStatus 0] []] }] }

/-- `b` initialized in a loop's body and live on its backedge; the body
clears `more`, so the run takes one iteration. -/
def backedgeScope : Lowered :=
  { prog := [{
      locals := [("more", "bool", .own), ("b", "Box<u64>", .own)],
      nodes := [
        nd [.init "more" (.leaf (lit (bool true)))] [1],
        nd [.branch (B "more")] [2, 4],
        nd [.init "b" (.leaf (lit (boxed (u 1))))] [3],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 1),
        nd [.scopeExit [["more", "b"]]] [5],
        nd [retStatus 0] []] }] }

/-- `step(true)`, whose first iteration binds the box `spare` and transfers
to `step(false)` with `spare` live. -/
def transferLocal : Lowered :=
  { prog := [{
      locals := [("seen", "u64", .own)],
      nodes := [
        nd [.call 1 [.own (lit (bool true))] [] (some "seen") false] [1],
        nd [.scopeExit [["seen"]]] [2],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own)], locals := [("spare", "Box<u64>", .own), ("high", "u64", .own)],
      result := some "u64",
      nodes := [
        nd [.branch (B "more")] [1, 4],
        nd [.init "spare" (.leaf (lit (boxed (u 1))))] [2],
        nd [.call 1 [.own (lit (bool false))] [] none true, .scopeExit [["more"]]] [3],
        nd [.transfer 1 1] [],
        nd [.init "high" (.leaf (lit (u 7)))] [5],
        nd [.scopeExit [["more"]]] [6],
        nd [.ret (some (.leaf (bare (B "high")))) none] []] }] }

/-- `take(b)`, whose one node passes its parameter to a self-tail call and
returns in place of the transfer. -/
def argAtReturn : Lowered :=
  { prog := [{
      locals := [("b", "Box<u64>", .own), ("seen", "u64", .own)],
      nodes := [
        nd [.init "b" (.leaf (lit (boxed (u 1))))] [1],
        nd [.call 1 [.own (mv (B "b"))] [] (some "seen") false] [2],
        nd [.scopeExit [["b", "seen"]]] [3],
        nd [retStatus 0] []] },
    { params := [("x", "Box<u64>", .own)], result := some "u64",
      nodes := [
        nd [.call 1 [.own (mv (B "x"))] [] none true, .ret (some (.leaf (lit (u 7)))) none] []] }] }

#guard firstPremisesHold joinScope
#guard resultsLandDead cells joinScope.pr joinScope.prog && !scopesClosed cells joinScope.pr joinScope.prog
#guard programReleasesOwners cells joinScope.pr joinScope.prog && stepPremisesHold joinScope
#guard firstPremisesHold backedgeScope
#guard resultsLandDead cells backedgeScope.pr backedgeScope.prog &&
  !scopesClosed cells backedgeScope.pr backedgeScope.prog
#guard programReleasesOwners cells backedgeScope.pr backedgeScope.prog && stepPremisesHold backedgeScope
#guard firstPremisesHold transferLocal
#guard resultsLandDead cells transferLocal.pr transferLocal.prog &&
  !scopesClosed cells transferLocal.pr transferLocal.prog
#guard programReleasesOwners cells transferLocal.pr transferLocal.prog && stepPremisesHold transferLocal
#guard !premisesHold argAtReturn && (premisesMissed argAtReturn).isEmpty
#eval expectEq "argAtReturn's nodes not formed" (unformedNodes argAtReturn) [(1, 0)]
#guard !programReleasesOwners cells argAtReturn.pr argAtReturn.prog && !tailCallsTransfer argAtReturn.prog
#guard stepPremisesHold argAtReturn
#eval expectEq "joinScope's owners lost" ((checkRun joinScope).of "ReleasedExactlyOnce")
  ["function 0 node 4: a scope exit ends an owner it does not release",
   "function 0 node 5: a return leaves an owner in its activation"]
#eval expectEq "backedgeScope's owners lost" ((checkRun backedgeScope).of "ReleasedExactlyOnce")
  ["function 0 node 4: a scope exit ends an owner it does not release",
   "function 0 node 5: a return leaves an owner in its activation"]
#eval expectEq "transferLocal's owners lost" ((checkRun transferLocal).of "ReleasedExactlyOnce")
  ["function 1 node 6: a return leaves an owner in its activation"]
#eval expectEq "argAtReturn's owners lost" ((checkRun argAtReturn).of "ReleasedExactlyOnce")
  ["function 1 node 0: a return leaves an owner in its activation"]

/-! ## Owners a scope exit ends without their handles

`ReleasedExactlyOnce` with its premises as corrected for the graphs above. In
`misfitAtExit` the node that initializes the ring `r` also ends its scope,
and its row writes a ring whose `len` is 1 and whose slot outside the window
holds the first handle: the binding has left scope after the node, so no
clause judges the shape of what the row leaves there, and the walk of
`Ring<Shared>`, which visits the window's slots, ends the second handle only.
In `tempInScopeExit` a self-tail call's node lists its argument temporary
`$arg1`, which holds the box the call passes, among the bindings its scope
exit ends, and the exit, which releases only declared bindings, does not
release it. Every step realizes its node and every premise holds; the first
run ends with the first handle never ended, and the second ends an owner its
scope exit does not release. Realization now also checks that an
initialization writes its source's value (`writesMatchSources`), which
refuses `misfitAtExit`'s ring initialization as well. The statement now takes walks that end exactly
the handles of the values they meet (`ExitsWalkTheirType`), which the release
of `r` does not, and scope exits that list only declared bindings
(`scopesNameDeclared` in `programReleasesOwners`), which the second graph
does not. `RealizesProgram`'s names premise, which block F's part 1 (#819)
added, refuses the second graph too: `$arg1` is a name the machine gives a
binding (`namesFormed`), so it is the one premise the graph misses. -/

/-- `ringRelease false`, its ring's initialization and its scope exit in one
node, the ring written with `len` 1 and the first handle outside its window. -/
def misfitAtExit : Lowered :=
  { prog := [{
      locals := [("x1", "Shared", .own), ("x2", "Shared", .own), ("slots", "RingSlots", .own),
        ("r", "Ring<Shared>", .own)],
      nodes := [
        nd [.share "x1" (.leaf (lit (u 0))) "u64"] [1],
        nd [.share "x2" (.leaf (lit (u 0))) "u64"] [2],
        nd [.init "slots" (.agg false 0 [mv (B "x1"), mv (B "x2")])] [3],
        nd [.init "r" (.agg false 0 [lit (u 2), lit (u 2), lit (u 1), mv (B "slots")]),
          .scopeExit [["x1", "x2", "slots", "r"]]] [4],
        nd [retStatus 0] []] }],
    patch := [((0, 3), patchRow (fun _ v =>
      match v with
      | .owned _ => .owned (storage 1 2 1 [some (.handle ([], 0)), some (.handle ([], 1))])
      | v => v) id)] }

/-- `step(true, b)`, whose self-tail call's scope exit lists `$arg1`. -/
def tempInScopeExit : Lowered :=
  { prog := [{
      locals := [("b", "Box<u64>", .own), ("seen", "u64", .own)],
      nodes := [
        nd [.init "b" (.leaf (lit (boxed (u 1))))] [1],
        nd [.call 1 [.own (lit (bool true)), .own (mv (B "b"))] [] (some "seen") false] [2],
        nd [.scopeExit [["b", "seen"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("x", "Box<u64>", .own)], locals := [("high", "u64", .own)],
      result := some "u64",
      nodes := [
        nd [.branch (B "more")] [1, 3],
        nd [.call 1 [.own (lit (bool false)), .own (mv (B "x"))] [] none true,
          .scopeExit [["more", "x", "$arg1"]]] [2],
        nd [.transfer 1 2] [],
        nd [.init "high" (.leaf (lit (u 7)))] [4],
        nd [.scopeExit [["more", "x"]]] [5],
        nd [.ret (some (.leaf (bare (B "high")))) none] []] }] }

/-- `programReleasesOwners` as first corrected, before `scopesNameDeclared`. -/
def returnsAndTransfers (L : Lowered) : Bool :=
  (programEvsAll cells L.pr L.prog fun _ b c st e =>
    match e with
    | .ret .. =>
      (evStep c st e).1.live.all fun x =>
        match b.decl? x with
        | some (t, .own) => cells.primitive t
        | _ => true
    | _ => true) && tailCallsTransfer L.prog

#guard premisesHold misfitAtExit && programReleasesOwners cells misfitAtExit.pr misfitAtExit.prog
-- The ring's initialization writes another ring than its source's, which
-- realization now refuses at that step (`writesMatchSources`); the run still
-- loses the handle.
#guard firstUnrealized misfitAtExit == some "function 0 node 3: what it writes" &&
  ((checkRun misfitAtExit).of "RowsKeepHandles").isEmpty
#guard handleLost misfitAtExit ([], 0)
#eval expectEq "misfitAtExit's exits whose walks miss a handle" ((checkRun misfitAtExit).of "ExitsWalkTheirType")
  ["function 0 node 3"]
#guard missesOnly tempInScopeExit ["namesFormed"] && returnsAndTransfers tempInScopeExit
#guard !scopesNameDeclared tempInScopeExit.prog && !programReleasesOwners cells tempInScopeExit.pr tempInScopeExit.prog
#guard stepPremisesHold tempInScopeExit && (checkRun tempInScopeExit).exit == some 0
#eval expectEq "tempInScopeExit's owners lost" ((checkRun tempInScopeExit).of "ReleasedExactlyOnce")
  ["function 1 node 1: a scope exit ends an owner it does not release"]

/-! ## Two displacing assignments, or two covering destructurings, in one node

`ReleaseFixedPerEdge`. A node assigns over the live boxes `x` and `y` and
leaves no scope; each assignment reads the value it displaces into a
temporary, and the node's control releases the temporaries [WIN-4]. Another
destructures `x` and `y`, of type `Outer`, each with `..` covering field 0,
whose value goes into a temporary the control releases [OWN-13]. Every step
realized its node, and each node's scope exit released one place twice: the
temporaries were named by the kind and the field alone, so the second
event's overwrote the first's, which no release reached. Each temporary is now
named by its event's index in the node as well (`evTempReleases`,
`coverName`), so the two events fill two temporaries and the scope exit
releases each once. -/

/-- `x = box(3); y = box(4);` in one node, over live boxes. -/
def twoDisplacements : Lowered :=
  { prog := [{
      locals := [("x", "Box<u64>", .own), ("y", "Box<u64>", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
        nd [.init "y" (.leaf (lit (boxed (u 2))))] [2],
        nd [.assign (B "x") (.leaf (lit (boxed (u 3)))), .assign (B "y") (.leaf (lit (boxed (u 4)))),
          .scopeExit []] [3],
        nd [.scopeExit [["x", "y"]]] [4],
        nd [retStatus 0] []] }] }

/-- The places the scope exit of the step at `pt` releases. -/
def releasedAt (L : Lowered) (pt : Pt) : List Place :=
  match stepAt L pt with
  | some (_, _, .ok _ _ (.scopeExit _ rel _)) => rel.map (·.1)
  | _ => []

/-- `let Outer { 1: a, .. } = move x; let Outer { 1: b, .. } = move y;` in
one node. -/
def twoCovers : Lowered :=
  { prog := [{
      locals := [("x", "Outer", .own), ("y", "Outer", .own), ("a", "u64", .own), ("b", "u64", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (strct [u 1]), lit (u 2)])] [1],
        nd [.init "y" (.agg false 0 [lit (strct [u 3]), lit (u 4)])] [2],
        nd [.destructure (mv (B "x")) [("a", 1)] [0], .destructure (mv (B "y")) [("b", 1)] [0],
          .scopeExit []] [3],
        nd [.scopeExit [["x", "y", "a", "b"]]] [4],
        nd [retStatus 0] []] }] }

#guard premisesHold twoDisplacements
#guard realizedThroughout (checkRun twoDisplacements)
#guard releasedAt twoDisplacements (0, 2) ==
  [Place.binding ([], 0) (tempName "old" 0), Place.binding ([], 0) (tempName "old" 1)]
#guard premisesHold twoCovers
#guard realizedThroughout (checkRun twoCovers)
#guard releasedAt twoCovers (0, 2) ==
  [Place.binding ([], 0) (coverName 0 0), Place.binding ([], 0) (coverName 1 0)]

/-! ## An execution the host terminates

`ReleasedExactlyOnce`, its end clause. The entry shares an object into `a`,
whose scope exit would end the handle. Before that exit the host terminates
the execution with a status that holds no handle [HOST-2]: the realized run
reaches the termination, since `terminateStep` takes it once as many host
effects as the inputs name have taken effect, whatever the strands hold. The
execution has ended with one handle given and none ended, so the clause as
first written, which spoke of every ended execution, is false here. The
clause now speaks of an execution the root context's return ended, a trace
with no `hostTermination` event, and so does its reading `Report.releasedOnce`.
`checkRun` steps strands only, so the run is taken to the scope exit's point
and then given the host's step. -/

/-- `a = share(0)`, then the scope exit that ends `a`'s handle and a return. -/
def sharedThenEnds : Lowered :=
  { prog := [{
      locals := [("a", "Shared", .own)],
      nodes := [
        nd [.share "a" (.leaf (lit (u 0))) "u64"] [1],
        nd [.scopeExit [["a"]]] [2],
        nd [retStatus 0] []] }] }

/-- Inputs under which the host terminates the execution, with status 0, once
no host effect has taken effect. -/
def terminatesAtOnce : Env := { inputs := { termination := some (0, .owned (status 0)) } }

/-- The run of `sharedThenEnds` up to its scope exit, then the host's
termination. -/
def terminatedAfterShare : Option Report :=
  let m := (checkRunUntil sharedThenEnds (· == (0, 1))).machine
  (Kernel.stepAt sharedThenEnds terminatesAtOnce m .terminate).map fun m' => ⟨m', []⟩

#guard premisesHold sharedThenEnds
#guard (checkRun sharedThenEnds).releasedOnce
#guard match terminatedAfterShare with
  | some r =>
    r.machine.ended.isSome && r.machine.trace.toList.any (fun e => e.kind matches .hostTermination _) &&
      !r.machine.objects.isEmpty &&
      (r.machine.objects.map (·.1)).all fun o =>
        handlesGiven r.machine.trace o == 1 && handlesEnded r.machine.trace o == 0
  | none => false
#guard (terminatedAfterShare.map (·.releasedOnce)) == some true

/-- The entry moves the one handle into its return value. The host can
instead terminate just before that move with the same status [HOST-2].
In either case creation gave one handle and nothing ended it [EXEC-2]. -/
def sharedThenReturns : Lowered :=
  { prog := [{
      locals := [("a", "Shared", .own)], result := some "Shared",
      nodes := [
        nd [.share "a" (.leaf (lit (u 0))) "u64"] [1],
        nd [.ret (some (.leaf (mv (B "a")))) none] []] }] }

#guard premisesHold sharedThenReturns

/-- Check the live object's count against its holders, also when the machine
keeps no event trace. Only the return consumes the binding. -/
def checkStatusHandle (record byHost : Bool) : IO Unit := do
  let o : ObjId := ([], 0)
  let h := Held.owned (.handle o)
  let env : Env := { inputs := { termination := if byHost then some (0, h) else none } }
  let some m := Kernel.stepAt sharedThenReturns env (Machine.start sharedThenReturns record) (.strand [])
    | throw (IO.userError "creation did not step")
  let some n := Kernel.stepAt sharedThenReturns env m (if byHost then .terminate else .strand [])
    | throw (IO.userError "execution did not end")
  expectEq "end status" (n.ended == some h) true
  let expectedBinding := if byHost then some h else none
  expectEq "handle in a" (n.store.root? (.binding ([], 0) "a") == expectedBinding) true
  expectEq "live object's count" ((n.obj? o).map fun ob => (ob.live, ob.handles)) (some (true, 1))
  expectEq "handles held at the end" (handlesHeld n o) 1

#eval checkStatusHandle true false
#eval checkStatusHandle false false
#eval checkStatusHandle true true
#eval checkStatusHandle false true

/-! ## The value of a captured symbol at a node that reads no symbol

`FramesAgree`. `r = &a[1]` is formed at node 1 and read at node 3, and node 2
initializes another binding. A valuation is any function of the machine and
the frame (`Realized.val`), and `RealizesProgram` and `ProvesHolds` read it
only through the accesses and the facts of the node a running frame is at.
Take the valuation of `checkRun` at every machine but the one whose frame is
at node 2, and there the one that gives the symbol `1` the value 0
(`driftVal`). Every step realizes its node: the run is clean under
`checkRun`'s valuation, and the step at node 2 realizes its node under
`driftVal` too, since its one access, the write of `x`, names no symbol. The
derivation states no fact, so `ProvesHolds` holds. At node 2 the frame does
not agree under `driftVal`: `r` holds slot 1, and its location `a[1]` selects
slot 0. `RealizesProgram` now takes that a step keeps the value of each
captured symbol a reference valid on entry to the next frame's node names
(`CapturesKept`): the symbol `1` is one (`heldSymsAt`), and the step to node 2
gives it 0 where the machine before gave it 1. -/

/-- `r = &a[1]`, an initialization that names no place of `a`, then a read
through `r`. -/
def heldIndex : Lowered :=
  { prog := [{
      locals := [("a", "Array<u64>", .own), ("r", "u64", .ref), ("x", "u64", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 5, u 6, u 7])))] [1],
        nd [.formRef "r" (at_ "a" [.index "Array<u64>" 1])] [2],
        nd [.init "x" (.leaf (lit (u 9)))] [3],
        nd [.read (via "r")] [4],
        nd [.scopeExit [["a", "r", "x"]]] [5],
        nd [retStatus 0] []] }] }

/-- The valuation that gives the captured symbol `1` the value 0 and every
other symbol its own number. -/
def driftVal (s : Sym) : Nat := if s == 1 then 0 else s.own

/-- The captured symbols the references valid on entry to a point's node name
(`AState.heldSyms`), each once. -/
def heldSymsAt (L : Lowered) (pt : Pt) : List Sym :=
  match L.prog[pt.1]? with
  | some b =>
    match ((analyzeBody cells (L.pr pt.1) b).pass.ins[pt.2]?).bind id with
    | some a => a.heldSyms.eraseDups
    | none => []
  | none => []

/-- At the first step at `pt`: whether the step realizes its node under
`val`, and whether the root frame agrees with the analysis's state on entry
to its node under `val` (`frameAgrees`). -/
def underVal (L : Lowered) (pt : Pt) (val : Valuation) : Option (Bool × Bool) :=
  match stepAt L pt, L.prog[pt.1]? with
  | some (m, f, res), some b =>
    match ((analyzeBody cells (L.pr pt.1) b).pass.ins[pt.2]?).bind id with
    | some a =>
      let ty := stackRootTy L.prog { node := fun p => some p } ((m.strands.head?.map (·.frames)).getD [])
      some (stepRealizes cells val L.prog { node := fun p => some p } L.pr pt.1 pt.2 m.store f.act (stepStoreBefore L m) ((rootFrame m).map (·.1.frames) |>.getD []) res,
        frameAgrees cells val m.store m.trace (ty m.store) b f.act [] [] a)
    | none => none
  | _, _ => none

#guard premisesHold heldIndex
#eval expectEq "heldIndex's run" ((checkRun heldIndex).findings, (checkRun heldIndex).exit) ([], some 0)
#eval expectEq "heldIndex's step and frame at node 2, each symbol its own number"
  (underVal heldIndex (0, 2) Sym.own) (some (true, true))
#eval expectEq "heldIndex's step and frame at node 2, the symbol `1` given 0"
  (underVal heldIndex (0, 2) driftVal) (some (true, false))
#eval expectEq "the symbols heldIndex's references valid at node 2 name" (heldSymsAt heldIndex (0, 2)) [1]

/-! ## One symbol captured twice, with two values

`StaticValidityIsRefValid` and `FramesAgree`, under the valuation `checkRun`
keeps. A body gives each captured symbol the binding it is read from
(`Body.syms`), and a step reads that binding each time it resolves a written
place that names the symbol. `staleCapture` names the symbol 200, read from
`k`, at two nodes with a write of `k` between them: `r = &a[200].0` while `k`
is 0, then `seen = a[200].0` while `k` is 1. `r` keeps slot 0 [REF-1], and its
location `a[200].0` selects slot 1 from the second capture on. The derivation
states that the symbols 200 and 201 differ, which holds at every machine: 200
has the value 0 and then 1, and 201 its own number until node 4 reads 0 for
it, when 200 has 1. So the assignment to `a[201]`, slot 0, is judged disjoint
from `a[200]` and keeps `r` valid [REF-2], while it replaces the box whose
field `r` holds, which ends `r` by the trace. Every step realizes its node.
The second read moves the symbol 200, which the reference `r`, valid on entry
to node 3, names: the run does not keep the captured symbols
(`CapturesKept`), and no statement about runs speaks of it. -/

/-- `r = &a[200].0` with `k` 0, `k` set to 1, a read of `a[200].0`, then an
assignment of `a[201]` with `j` 0, the slot `r` was formed in. -/
def staleCapture : Lowered :=
  { prog := [{
      locals := [("a", "Slots<Box<u64>>", .own), ("k", "u64", .own), ("j", "u64", .own), ("r", "u64", .ref),
        ("seen", "u64", .own)],
      syms := [(200, "k"), (201, "j")],
      nodes := [
        nd [.init "a" (.leaf (lit (full [boxed (u 1), boxed (u 2)]))), .init "k" (.leaf (lit (u 0))),
          .init "j" (.leaf (lit (u 0)))] [1],
        nd [.formRef "r" (at_ "a" [.index "Slots<Box<u64>>" 200, .field 0])] [2],
        nd [.assign (B "k") (.leaf (lit (u 1))), .scopeExit []] [3],
        nd [.init "seen" (.leaf (bare (at_ "a" [.index "Slots<Box<u64>>" 200, .field 0])))] [4],
        nd [.assign (at_ "a" [.index "Slots<Box<u64>>" 201]) (.leaf (lit (boxed (u 9)))), .scopeExit []] [5],
        nd [.scopeExit [["a", "k", "j", "r", "seen"]]] [6],
        nd [retStatus 0] []] }],
    facts := [(0, .ne 200 201)] }

#guard premisesHold staleCapture
#guard realizedThroughout (checkRun staleCapture)
#eval expectEq "staleCapture's run ends" ((checkRun staleCapture).exit) (some 0)
#eval expectEq "staleCapture's frames that do not agree" ((checkRun staleCapture).of "FrameAgrees")
  ["function 0 node 3", "function 0 node 4", "function 0 node 5"]
#eval expectEq "staleCapture's reference valid by the analysis and not by the trace"
  ((checkRun staleCapture).of "StaticValidityIsRefValid") ["function 0 node 5: r"]
#eval expectEq "staleCapture's moved symbols" ((checkRun staleCapture).of "CapturesKept")
  ["function 0 node 3: symbol 200"]

/-! ## A reference formed again in each iteration of a loop

`recaptureLoop before` forms `r = &a[before]` ahead of a loop whose body
forms `r = &a[200]` and then writes `k`, the binding the symbol 200 is read
from; the loop runs twice. Whatever `before` is, the two formations reach the
head with one static shape, and the head's description of `r` is that shape
with the head's opaque identity in place of the index, `a[ι]` [REF-1], which
names neither 100 nor 200: the symbol 200 has the value 0 in the first
iteration and 1 in the second, and no reference the analysis holds valid
names it when its value changes. `ι` takes on each arrival the index of what
`r` holds (`CapturesKept`), so both runs are clean. Before the head had the
identities it kept `a[200]` when `before` was 200, and on the second arrival
at the body's formation `r` held slot 0 while its location selected slot 1:
the step that moved the symbol 200 while `r` named it was the first whose
frame did not agree. -/

/-- `r = &a[before]`, then a loop of two iterations whose body forms
`r = &a[200]` and sets `k` to 1, then a read through `r`. -/
def recaptureLoop (before : Sym) : Lowered :=
  { prog := [{
      locals := [("a", "Array<u64>", .own), ("k", "u64", .own), ("more", "bool", .own), ("again", "bool", .own),
        ("r", "u64", .ref)],
      syms := [(100, "k"), (200, "k")],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 5, u 6, u 7]))), .init "k" (.leaf (lit (u 0))),
          .init "more" (.leaf (lit (bool true))), .init "again" (.leaf (lit (bool true)))] [1],
        nd [.formRef "r" (at_ "a" [.index "Array<u64>" before])] [2],
        nd [.branch (B "more")] [3, 7],
        nd [.formRef "r" (at_ "a" [.index "Array<u64>" 200])] [4],
        nd [.assign (B "k") (.leaf (lit (u 1))), .scopeExit []] [5],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .scopeExit []] [6],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [.read (via "r")] [8],
        nd [.scopeExit [["a", "k", "more", "again", "r"]]] [9],
        nd [retStatus 0] []] }] }

#guard premisesHold (recaptureLoop 100) && premisesHold (recaptureLoop 200)
#eval expectEq "recaptureLoop's run, the symbols before and in the loop two"
  ((checkRun (recaptureLoop 100)).findings, (checkRun (recaptureLoop 100)).exit) ([], some 0)
#eval expectEq "recaptureLoop's run, one symbol before and in the loop"
  ((checkRun (recaptureLoop 200)).findings, (checkRun (recaptureLoop 200)).exit) ([], some 0)

/-! ## A self transfer that writes a value of another shape into a parameter

`GotoStepAgrees` and `FramesAgree`. `f(more, left)` releases `left` at its
entry and, while `more` holds, transfers to itself with a new box. The
transfer's step in `misfitTransfer` writes a `u64` into `left: Box<u64>`. It
makes the transfer's accesses, and it leaves what the node gives: the state
after the transfer's node holds no parameter live, since the tail call's
scope exit ended them, so no clause reads `left`. The entry's step releases
`left` whatever it holds, so it realizes its node too. At the entry, after
the transfer, `left` is live and holds no `Box<u64>`: the frame does not
agree. What a step leaves now includes that after a transfer each value
parameter holds a value of its type and each reference parameter the
reference its argument temporary held (`transferLeaves`), and what it writes
that a value parameter receives what its temporary held (`evWrites`), which
is checked first, so the transfer's step is the first not to realize its
node. -/

/-- `main` calls `f(true, box)`; `f` releases `left` and, while `more`
holds, transfers to `f(false, box)`. -/
def releasingTransfer : Lowered :=
  { prog := [{
      locals := [("left", "Box<u64>", .own)],
      nodes := [
        nd [.init "left" (.leaf (lit (boxed (u 2))))] [1],
        nd [.call 1 [.own (lit (bool true)), .own (mv (B "left"))] [] none false] [2],
        nd [.scopeExit [["left"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("left", "Box<u64>", .own)],
      nodes := [
        nd [.scopeExit [["left"]]] [1],
        nd [.branch (B "more")] [2, 4],
        nd [.call 1 [.own (lit (bool false)), .own (lit (boxed (u 3)))] [] none true, .scopeExit [["more"]]] [3],
        nd [.transfer 1 2] [],
        nd [.scopeExit [["more"]]] [5],
        nd [retUnit] []] }] }

/-- `releasingTransfer` with the transfer's row writing `5` into `left`. -/
def misfitTransfer : Lowered :=
  { releasingTransfer with
    patch := [((1, 3), patchRow (fun p v =>
      match p with
      | ⟨.binding _ "left", []⟩ => .owned (u 5)
      | _ => v) id)] }

#guard premisesHold releasingTransfer
#eval expectEq "releasingTransfer's run"
  ((checkRun releasingTransfer).findings, (checkRun releasingTransfer).exit) ([], some 0)
#eval expectEq "misfitTransfer's first unrealized step" (firstUnrealized misfitTransfer)
  (some "function 1 node 3: what it writes")
#eval expectEq "misfitTransfer's frames that do not agree" ((checkRun misfitTransfer).of "FrameAgrees")
  ["function 1 node 0"]

/-! ## An owner initialized in the transfer node

`GotoStepAgrees`. After the tail call's scope exit, the transfer node
initializes a box in a binding the body does not declare. No ordinary edge
leads from that node to a state with the binding live. The transfer goes
straight to the entry, which owns only its parameters [FN-10]. The run
has no reference, captured symbol, creation or proof query. A transfer is now
its node's only event (`nodeFormed`), so the program is not formed. -/

def transferExtraOwner : Lowered :=
  let b := releasingTransfer.prog.getD 1 {}
  let transfer := nd [.init "spare" (.leaf (lit (boxed (u 1)))), .transfer 1 2] []
  { releasingTransfer with
    prog := releasingTransfer.prog.set 1 { b with nodes := b.nodes.set 3 transfer } }

#guard accepted cells transferExtraOwner.pr transferExtraOwner.prog
#guard programArgsApart cells transferExtraOwner.pr transferExtraOwner.prog
#eval expectEq "transferExtraOwner's other premises" (premisesMissed transferExtraOwner) []
#guard realizedThroughout (checkRun transferExtraOwner)
#guard ((checkRunUntil transferExtraOwner (· == (1, 3))).of "FrameAgrees").isEmpty
#eval expectEq "transferExtraOwner's first frame disagreement"
  ((checkRun transferExtraOwner).of "FrameAgrees").head? (some "function 1 node 0")
#guard !programFormed cells transferExtraOwner.pr transferExtraOwner.prog
#eval expectEq "transferExtraOwner's nodes not formed" (unformedNodes transferExtraOwner) [(1, 3)]

/-! ## An owner left in a temporary by the transfer's node

`GotoStepAgrees`. The transfer's node has only declared value binders and
leaves none of them live. A selection of variant 0 of a struct covers field 0:
the struct has no variant, so the node owes the covered field no release
[OWN-13], and the lowering still writes the field, a box, to its temporary
before it hands the parameters over. No row is patched. A transfer is now its
node's only event (`nodeFormed`), so the program is not formed, and a
selection names a variant its operand's type has (`evTyped`), so the program's
events are not typed (`callsTyped`) [OWN-13]. -/

def transferCover : Lowered :=
  let b := releasingTransfer.prog.getD 1 {}
  let transfer := nd [.init "parcel" (.agg false 0 [lit (boxed (u 1))]),
      .select (mv (B "parcel")) 0 [] [0], .transfer 1 2] []
  let f := { b with locals := [("parcel", "Holder", .own)], nodes := b.nodes.set 3 transfer }
  { releasingTransfer with prog := releasingTransfer.prog.set 1 f }

#guard accepted cells transferCover.pr transferCover.prog
#guard programArgsApart cells transferCover.pr transferCover.prog
#eval expectEq "transferCover's other premises" (premisesMissed transferCover) ["callsTyped"]
#guard realizedThroughout (checkRun transferCover)
#guard ((checkRunUntil transferCover (· == (1, 3))).of "FrameAgrees").isEmpty
#eval expectEq "transferCover's first frame disagreement"
  ((checkRun transferCover).of "FrameAgrees").head? (some "function 1 node 0")
#guard (match stepAt transferCover (1, 3) with
  | some (_, f, .ok store _ (.goto (1, 0))) =>
    (match store.root? (.binding f.act (coverName 1 0)) with
     | some (.owned v) => v == boxed (u 1)
     | _ => false)
  | _ => false)
#guard !programFormed cells transferCover.pr transferCover.prog
#eval expectEq "transferCover's nodes not formed" (unformedNodes transferCover) [(1, 3)]

/-! ## A covered field of a struct selected as a variant, with no transfer

`RowOwnersLive`. `transferCover`'s selection in a node of
its own, which a scope exit ends: the covered box is in a temporary no release
of the node names. The program's events are not typed (`callsTyped`):
event typing requires a variant of the operand's type with the covered
field (`armFieldsTyped`). "The owners after a selection that consumes a
struct" below reads its row. -/

def structArm : Lowered :=
  { prog := [{
      locals := [("parcel", "Holder", .own)],
      nodes := [
        nd [.init "parcel" (.agg false 0 [lit (boxed (u 1))])] [1],
        nd [.select (mv (B "parcel")) 0 [] [0], .scopeExit []] [2],
        nd [retStatus 0] []] }] }

#guard realizedThroughout (checkRun structArm)
#eval expectEq "structArm's rows after which the frame does not agree"
  ((checkRun structArm).of "RowEventsAgree") ["function 0 node 1", "function 0 node 2"]

/-! ## A transfer's node whose live binding is of a type that is primitive and holds a handle

`GotoStepAgrees`. The program's form lets a transfer's node leave an own-mode
binding of a primitive type live (`scopesClosed`), since a primitive value owns
nothing. `handleWordCells` are the fixtures' cells with `Shared`, the type of a
handle, also primitive: a handle fits the type and its release does work. Under
them `liveHandleTransfer` is formed, and its transfer leaves `h` holding a
handle the entry's state holds dead. The run is the lowering's under the
fixtures' cells, which the cells' `primitive` does not change here: no node
writes a place a reference names. The cells are now lawful only where no
primitive type is a handle (`LawfulCells`, TYPE-1), the clause item 942 added
for `primitiveHandleCells` above, and `handleWordCells` are not. -/

def handleWordCells : TypeCells T := { cells with primitive := fun t => t == "Shared" || cells.primitive t }

def liveHandleTransfer : Lowered :=
  { prog := [{
      nodes := [
        nd [.call 1 [.own (lit (bool true))] [] none false] [1],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own)],
      locals := [("h", "Shared", .own)],
      nodes := [
        nd [.branch (B "more")] [1, 4],
        nd [.share "h" (.leaf (lit (u 0))) "u64"] [2],
        nd [.call 1 [.own (lit (bool false))] [] none true, .scopeExit [["more"]]] [3],
        nd [.transfer 1 1] [],
        nd [.scopeExit [["more"]]] [5],
        nd [retUnit] []] }] }

#guard handleWordCells.primitive "Shared" && handleWordCells.handle "Shared"
#guard fitsTy handleWordCells "Shared" (.handle ([], 0)) && (Owned.handle ([], 0)).releaseWork
#guard accepted handleWordCells liveHandleTransfer.pr liveHandleTransfer.prog
#guard programFormed handleWordCells liveHandleTransfer.pr liveHandleTransfer.prog
#guard callsTyped handleWordCells liveHandleTransfer.prog
#guard accepted cells liveHandleTransfer.pr liveHandleTransfer.prog
#guard !scopesClosed cells liveHandleTransfer.pr liveHandleTransfer.prog
#guard realizedThroughout (checkRun liveHandleTransfer)
#guard ((checkRunUntil liveHandleTransfer (· == (1, 3))).of "FrameAgrees").isEmpty
#eval expectEq "liveHandleTransfer's first frame disagreement"
  ((checkRun liveHandleTransfer).of "FrameAgrees").head? (some "function 1 node 0")

example : ¬ LawfulCells handleWordCells := by
  intro h
  have hh : handleWordCells.handle "Shared" = true := by
    first
      | rfl
      | decide +kernel
      | simp [handleWordCells, cells, row, rows]
  have hp : handleWordCells.primitive "Shared" = true := by
    first
      | rfl
      | decide +kernel
      | simp [handleWordCells]
  have hn := h.primitive_not_handle "Shared" hp
  rw [hh] at hn
  cases hn

/-! ## A binding initialized while a reference names a place under it

`RowEventsAgree` and `StaticValidityIsRefValid`. `reinit` initializes `x`,
forms `r = &x.0` and initializes `x` again. An initialization ends no
reference in the analysis (`evStep`), and the second one writes the whole of
`x`, a proper prefix of the place `r` holds, which ends `r` by the trace.
Every step realizes its node: the second initialization makes its node's one
access and leaves `x` holding a box. The analysis now gives a binding an event
initializes a write of the whole binding (`evStep`, `writeEffect`), which ends
`r` [REF-2]. -/

/-- `x` initialized, `r = &x.0`, `x` initialized again. -/
def reinit : Lowered :=
  { prog := [{
      locals := [("x", "Box<u64>", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
        nd [.formRef "r" (at_ "x" [.field 0])] [2],
        nd [.init "x" (.leaf (lit (boxed (u 2))))] [3],
        nd [.scopeExit [["x", "r"]]] [4],
        nd [retStatus 0] []] }] }

#guard premisesHold reinit
#eval expectEq "reinit's unrealized steps" ((checkRun reinit).of "realizes") []
#eval expectEq "reinit: r valid on entry to node 3" (validAt reinit 0 3 "r") false
#eval expectEq "reinit's frames that do not agree" ((checkRun reinit).of "FrameAgrees") []
#eval expectEq "reinit's reference valid by the analysis and not by the trace"
  ((checkRun reinit).of "StaticValidityIsRefValid") []

/-! ## A value assigned to a reference variable

`RowEventsAgree`. `valueIntoRefVar` forms `r = &x` and then assigns a value
to `r` written with no referent step. The analysis judges the assignment as
a store to a place of `r`'s referent type and keeps `r` valid; the step
writes the value into `r`'s binding, which then holds no reference. Every
step realized its node. A formed node now writes no value into a reference
variable's binding (`nodeFormed`, `Ev.valueWrites`), so the program is not
formed. Since item 920 a step writes unchanged a reference it read only at a
transfer's node (`transferBindMatches`), and the assignment's step keeps the value
it displaces, `r`'s reference, in a temporary (`$old`), so that step realizes
no node either. -/

/-- `r = &x`, then `set r = 2` with `r` written as a place. -/
def valueIntoRefVar : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.assign (B "r") (.leaf (lit (u 2))), .scopeExit []] [3],
        nd [.scopeExit [["x", "r"]]] [4],
        nd [retStatus 0] []] }] }

#guard !premisesHold valueIntoRefVar
#eval expectEq "valueIntoRefVar's untyped write and displaced reference"
  ((checkRun valueIntoRefVar).of "realizes", leavesAt valueIntoRefVar (0, 2))
  (["function 0 node 2"], some false)
#eval expectEq "valueIntoRefVar's frames that do not agree" ((checkRun valueIntoRefVar).of "FrameAgrees")
  ["function 0 node 3"]

/-! ## A reference formed to a slot past the storage's length

`RowEventsAgree` and `ValidReferenceExists`. `pastLen` forms `r = &a[5]` on an
array of three. Chapter 7's judgments ask no bound of a subscript, which
[OP-4] owes, and no premise states it. The formation makes its node's accesses
and binds `r` to the place its location selects, `a`'s slot 5, which does not
exist. Every step realized its node. A reference a location holds is now
selected with each subscript below its base's `len` (`locHolds`,
`Loc.boundedAt`), so the formation's step is the first not to realize its
node. -/

/-- `r = &a[5]` with `a` an array of three. -/
def pastLen : Lowered :=
  { prog := [{
      locals := [("a", "Array<u64>", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 5, u 6, u 7])))] [1],
        nd [.formRef "r" (at_ "a" [.index "Array<u64>" 5])] [2],
        nd [.scopeExit [["a", "r"]]] [3],
        nd [retStatus 0] []] }] }

#guard premisesHold pastLen
#eval expectEq "pastLen's first unrealized step" (firstUnrealized pastLen) (some "function 0 node 1: what it leaves")
#eval expectEq "pastLen's frames that do not agree" ((checkRun pastLen).of "FrameAgrees") ["function 0 node 2"]
#eval expectEq "pastLen's reference to a place that does not exist"
  ((checkRun pastLen).of "ValidReferenceExists") ["function 0 node 2: r"]

/-! ## A shared object's handle written to a binding of another type

`CreateStepAgrees`. `shareIntoWord` creates a shared object and binds its
handle to `x: u64`. The creation's step realizes its node: the state it
creates has its type's shape, and the place its control writes later is
exempt from what the step leaves. The next node's step releases `x` whatever
it holds, so it realizes its node too. On entry to that node `x` is live and
holds a handle, which `u64` does not take. The typing of events now asks a
creation's binding to be of a type that holds a handle (`evTyped`), so the
program is not typed. -/

/-- A shared object created with its handle bound to `x: u64`, which the next
node releases. -/
def shareIntoWord : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own)],
      nodes := [
        nd [.share "x" (.leaf (lit (u 1))) "u64"] [1],
        nd [.scopeExit [["x"]]] [2],
        nd [retStatus 0] []] }] }

#guard !premisesHold shareIntoWord && !callsTyped cells shareIntoWord.prog
#eval expectEq "shareIntoWord's unrealized steps" ((checkRun shareIntoWord).of "realizes") []
#eval expectEq "shareIntoWord's frames that do not agree" ((checkRun shareIntoWord).of "FrameAgrees")
  ["function 0 node 1"]

/-! ## The captured symbols of the references a run holds valid

What the runs above with a symbol given two values have in common: across one
step, a frame that waits keeps the value of every symbol, and the frame about
to take a step keeps the value of each symbol that a reference valid on entry
to its node names in a location, including a cover's suffix (`AState.heldSyms`),
where the node's loop, if it is a head, may not rebind the reference; a
reference it may rebind names the head's identities, whose values make its
description select what it holds (`CapturesCarried`). `RealizesProgram` takes
it (`CapturesKept`), and every run is checked against it under the valuation
`checkRun` keeps (`capturesMoved`): every accepted case's run keeps the
symbols (`unclean`), and so do the clean runs above; `staleCapture` does not,
at the step whose frame is the first that does not agree. -/

#eval expectEq "clean runs above that move a symbol a valid reference names"
  ([("heldIndex", heldIndex), ("recaptureLoop 100", recaptureLoop 100), ("releasingTransfer", releasingTransfer)].filterMap
    fun (n, L) => if ((checkRun L).of "CapturesKept").isEmpty then none else some n) []

/-! ## Other events that write a reference variable's binding with a value

`RowEventsAgree`, as `valueIntoRefVar`. An initialization, a removal from a
window and a destructuring each name a binding they write with a value, and
an exchange writes both its places; no clause asks of the event that such a
binding is no reference variable. `initIntoRefVar` initializes `r` after
`r = &x`, `popIntoRefVar` removes a window's last element into `r` and
`destructureIntoRefVar` binds `r` to a field: the step writes a value into
`r`'s binding, it realizes its node, and the analysis keeps `r` valid at `x`,
so the frame does not agree on entry to the next node. Each of the three
makes `r` live, and a node entered with a live binding that is no own-mode
binding is not formed (`nodeFormed`), so the three programs do not meet
`programFormed`: the clause refuses the node after the write, not the write.
A destructuring's binders are own-mode bindings of their fields' types
(`evTyped`), so `destructureIntoRefVar`'s events are not typed either, and
since item 1637 an end take's binding is an own-mode binding of the window's
element type, so `popIntoRefVar`'s are not.
`swapRefVars` exchanges `r` and `s`, written with no referent step, after
`r = &x` and `s = &y`: each binding then holds the other's reference, written
unchanged from what the step read, while the analysis keeps `r` at `x` and
`s` at `y`. An exchange makes no binding live. The fixtures' lowering gives
an exchange of reference bindings no row, and a step that is
not defined realizes its node, so `swapRefVars` gives the exchange's node the
row that reads both bindings and writes each with what the other held;
`swapRefVarsUnlowered` is the program with no such row, whose run stops at
that node. A formed node now writes no value into a reference variable's
binding (`nodeFormed`, `Ev.valueWrites`), which refuses the node of the
writing event in each of the four programs (`unformedNodes`, below). Since
item 920 a step writes unchanged a reference it read only at a transfer's
node (`transferBindMatches`), so `swapRefVars`' exchange realizes no node either. -/

/-- `r = &x`, then `r` initialized with `2`. -/
def initIntoRefVar : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.init "r" (.leaf (lit (u 2)))] [3],
        nd [.scopeExit [["x", "r"]]] [4],
        nd [retStatus 0] []] }] }

/-- `r = &x`, then the last element of `s` removed into `r`. -/
def popIntoRefVar : Lowered :=
  { prog := [{
      locals := [("s", "Slots<u64>", .own), ("x", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "s" (.leaf (lit (full [u 1, u 2]))), .init "x" (.leaf (lit (u 3)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.pop (B "s") "r"] [3],
        nd [.scopeExit [["s", "x", "r"]]] [4],
        nd [retStatus 0] []] }] }

/-- `r = &x`, then `t` destructured with `r` bound to its field. -/
def destructureIntoRefVar : Lowered :=
  { prog := [{
      locals := [("t", "Token", .own), ("x", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "t" (.agg false 0 [lit (u 1)]), .init "x" (.leaf (lit (u 3)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.destructure (mv (B "t")) [("r", 0)] []] [3],
        nd [.scopeExit [["t", "x", "r"]]] [4],
        nd [retStatus 0] []] }] }

/-- `r = &x`, `s = &y`, then `r` and `s` exchanged as places, with no row
for the exchange. -/
def swapRefVarsUnlowered : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own), ("r", "u64", .ref), ("s", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .init "y" (.leaf (lit (u 2)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.formRef "s" (B "y")] [3],
        nd [.swap (B "r") (B "s")] [4],
        nd [.scopeExit [["x", "y", "r", "s"]]] [5],
        nd [retStatus 0] []] }] }

/-- `swapRefVarsUnlowered` with the exchange's row: a read of each binding,
then a write of each with what the other held. -/
def swapRefVars : Lowered :=
  { swapRefVarsUnlowered with
    patch := [((0, 3), fun _ =>
      let r := Place.binding ([], 0) "r"
      let s := Place.binding ([], 0) "s"
      .read r fun hr => .read s fun hs => .write r hs (.write s hr (.finish (.goto (0, 4)))))] }

/-- Whether a program's nodes are formed and its events typed, the steps of
its run that realize no node, and its frames that do not agree. -/
def writeProbe (L : Lowered) : Bool × Bool × List String × List String :=
  (programFormed cells L.pr L.prog, callsTyped cells L.prog, (checkRun L).of "realizes",
    (checkRun L).of "FrameAgrees")

#eval expectEq "initIntoRefVar: formed, typed, unrealized steps and frames that do not agree"
  (writeProbe initIntoRefVar) (false, true, [], ["function 0 node 3"])
#eval expectEq "popIntoRefVar: formed, typed, unrealized steps and frames that do not agree"
  (writeProbe popIntoRefVar) (false, false, [], ["function 0 node 3"])
#eval expectEq "destructureIntoRefVar: formed, typed, unrealized steps and frames that do not agree"
  (writeProbe destructureIntoRefVar) (false, false, [], ["function 0 node 3"])
#eval expectEq "swapRefVarsUnlowered's run: whether it stops at the exchange, and its findings"
  ((checkRun swapRefVarsUnlowered).stuck swapRefVarsUnlowered, (checkRun swapRefVarsUnlowered).exit,
    (checkRun swapRefVarsUnlowered).findings)
  (true, none, [])
#eval expectEq "swapRefVars' premises, unrealized steps and frames that do not agree"
  (premisesHold swapRefVars, (checkRun swapRefVars).of "realizes", (checkRun swapRefVars).of "FrameAgrees")
  (false, ["function 0 node 3"], ["function 0 node 4"])
#guard leavesAt swapRefVars (0, 3) == some false

/-! ## A self transfer that passes two references crosswise

`GotoStepAgrees` and `FramesAgree`. `twoKindsTransfer`'s `f` takes `p: &u64`
and `q: &u8` and transfers to itself once, passing each on as itself.
`crossedTransfer`'s transfer writes into `p` and its entry target what the
argument temporary of `q` held, and into `q` and its entry target what that of
`p` held. Each reference it writes is one the step consumed, written unchanged
(`transferBindMatches`), each parameter and its entry target hold one reference
(`entryHeld`), and each entry target holds a word, which fits either type
(`fitsIn`), so every step used to realize its node. At the entry after the transfer
`main`'s frame no longer held what it passed (`argsHeld`, the clause for
waiting frames as first written): `p`'s target is its `u8`, which no argument
of type `&u64` gives. Under the clause as block F's part 1 (#819) corrected
it, which reads only the references the frames hold, `f`'s own frame does not
agree there: its entry target for `p` is a `u8`, no part of type `u64` of its
root (`refsTyped`). What a step leaves now
includes that after a transfer each reference parameter holds the reference
its own argument temporary held (`transferLeaves`), so the transfer's step is
the first not to realize its node. Two parameters of types of different shapes
crossed so are refused by `fitsIn` already. -/

/-- `main` passes `&x`, a `u64`, and `&y`, a `u8`, to `f`, which reads both
and transfers to itself once with `&p^` and `&q^`. -/
def twoKindsTransfer : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u8", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .init "y" (.leaf (lit (.int 8 false 2)))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (B "x"), .ref (B "y")] [] none false] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "u64", .ref), ("q", "u8", .ref)],
      row := [rowReads "p", rowReads "q"],
      nodes := [
        nd [.branch (B "more")] [1, 3],
        nd [.call 1 [.own (lit (bool false)), .ref (via "p"), .ref (via "q")] [] none true,
          .scopeExit [["more", "p", "q"]]] [2],
        nd [.transfer 1 3] [],
        nd [.scopeExit [["more", "p", "q"]]] [4],
        nd [retUnit] []] }] }

/-- `twoKindsTransfer` with its transfer passing `p` the reference `q`'s
argument temporary held, `main`'s `y`, and `q` the one `p`'s held, `main`'s
`x`. -/
def crossedTransfer : Lowered :=
  { twoKindsTransfer with
    patch := [((1, 2), patchRow (fun p v =>
      match p with
      | ⟨.binding _ x, []⟩ =>
        if x == "p" || x == entryName "p" then .ref (Place.binding ([], 0) "y")
        else if x == "q" || x == entryName "q" then .ref (Place.binding ([], 0) "x")
        else v
      | _ => v) id)] }

#guard premisesHold twoKindsTransfer
#eval expectEq "twoKindsTransfer's run"
  ((checkRun twoKindsTransfer).findings, (checkRun twoKindsTransfer).exit) ([], some 0)
#eval expectEq "crossedTransfer's first unrealized step" (firstUnrealized crossedTransfer)
  (some "function 1 node 2: what it leaves")
#guard ((checkRun crossedTransfer).of "FrameAgrees").contains "function 1 node 0"

/-! ## A transfer as its node's only event, over the transcribed cases

`GotoStepAgrees`. Of three conditions on the graph compared on
`transferExtraOwner` and `transferCover` (item 920's section of
`research/investigations/spec-redesign/LEAN-L4.md`), only that a transfer is
its node's only event refused both, and it is now a clause of `nodeFormed`.
Every transcribed case is formed under it (`unformed`, in
`OwnershipCases.lean`), at least one of them with a transfer's node, and so
are `releasingTransfer` and `twoKindsTransfer` (`premisesHold`). -/

#guard labeled.any fun (_, c) => c.low.prog.any (·.nodes.any Node.transfers)

/-! ## A row entry on an owned parameter

`GotoStepAgrees`. A row is declared only on reference parameters [EFF-1]:
after a transfer the frame invariant compares the entries of two parameters
below the targets the parameters were passed (`rowsApartHeld`), which an owned
parameter has none of. The program's form now says so (`rowsOnRefParams`);
`ownRowEntry` meets every other clause of it. -/

/-- `main` calls `f(1)`, whose row writes its owned parameter `n`. -/
def ownRowEntry : Lowered :=
  { prog := [{
      nodes := [
        nd [.call 1 [.own (lit (u 1))] [] none false] [1],
        nd [retStatus 0] []] },
    { params := [("n", "u64", .own)], row := [rowWrites "n"],
      nodes := [
        nd [.scopeExit [["n"]]] [1],
        nd [retUnit] []] }] }

#guard programNodesFormed cells ownRowEntry.pr ownRowEntry.prog && ownRowEntry.prog.all (·.edgesFormed) &&
  scopesClosed cells ownRowEntry.pr ownRowEntry.prog && resultsLandDead cells ownRowEntry.pr ownRowEntry.prog
#guard !rowsOnRefParams ownRowEntry.prog && !programFormed cells ownRowEntry.pr ownRowEntry.prog

/-! ## A claim in place of a reference parameter's write

`GotoStepAgrees` and `StaticValidityIsRefValid`. The tail call's scope exit
ended `p`, and the transfer binds it again [REF-2, FN-10]. A claim is an
access of a one-word cell's word that reads the value the word holds and may
write one [SHARE-3]; the machine admits it at a binding, records it as a
write and records no reference with it. `claimedTransfer` writes the same
reference and `claimAtHandoff false` leaves the old one in place. Neither
records the new binding that the transfer needs [REF-1, FN-10]. -/

/-- Replace the first whole write to x by a claim. -/
def claimWholeWrite (x : String) (write : Bool) : Row Pt → Row Pt
  | .read p k => .read p fun h => claimWholeWrite x write (k h)
  | .consume p k mark => .consume p (fun h => claimWholeWrite x write (k h)) mark
  | .write p v next =>
    if (match p with
        | ⟨.binding _ y, []⟩ => y == x
        | _ => false) then
      .claim p (fun _ => if write then some v else none) (fun _ => next)
    else .write p v (claimWholeWrite x write next)
  | row => row

def claimAtHandoff (write : Bool) : Lowered :=
  { twoKindsTransfer with patch := [((1, 2), claimWholeWrite "p" write)] }

def claimedTransfer : Lowered := claimAtHandoff true

def claimKeepsParameter : Lowered := claimAtHandoff false

/-- Inspect the trace on either side of the handoff, with the same target
in the parameter and its entry binding. -/
def handoffRecord (L : Lowered) : Option (Bool × Bool × Bool) := do
  let (m, f, .ok _ _ _) ← stepAt L (1, 2) | none
  let (m', g) ← stepAfter L (1, 2)
  let p := Root.binding f.act "p"
  guard (g.point == (1, 0) && g.act == f.act && entryHeldAt L (1, 2) == some true)
  guard (heldTargets m.store p == [Place.binding ([], 0) "x"] &&
    heldTargets m'.store p == heldTargets m.store p && (lastBind m.trace p).isSome)
  return (refValid m.trace p, lastBind m.trace p == lastBind m'.trace p, refValid m'.trace p)

#guard handoffRecord twoKindsTransfer == some (false, false, true)

def checkHandoffClaim (L : Lowered) (label : String) : IO Unit := do
  let r := checkRun L
  expectEq (label ++ " before the transfer") ((checkRunUntil L (· == (1, 2))).of "FrameAgrees") []
  expectEq (label ++ " at the handoff and re-entry") (premisesHold L, handoffRecord L,
    (r.of "FrameAgrees").head?, (r.of "StaticValidityIsRefValid").head?)
    (true, some (false, true, false), some "function 1 node 0", some "function 1 node 0: p")
  expectEq label (r.of "realizes") ["function 1 node 2"]

#eval checkHandoffClaim claimedTransfer "claim writes the reference"
#eval checkHandoffClaim claimKeepsParameter "claim keeps the old reference"

/-! ## A tail argument copied from another reference the step read

`GotoStepAgrees`. `ownParamTransfer` forms `r = &k` to its own parameter `k`
and reads it in the node of its tail call, which passes `&p^` on. A reference
a step wrote could be any one it read, written unchanged, as when a
transfer moves a temporary into a parameter. `copiedTailRef`'s tail
call writes into `p`'s argument temporary the reference it read from `r`. The
temporary's target, `k`, holds a `u64` and is a `u64` of its root, so every
clause on temporaries held up to the transfer, which leaves `p`'s entry
target a binding of its own activation. `k` stays in scope to the return, so
that the entry target holds a `u64` at every later step and each of them
realizes its node (`fitsIn`). A reference the step read is now written
unchanged only at a transfer's node (`transferBindMatches`), and a tail call's
temporary holds what its argument's place names (`tailArgsHeld`), so the tail
call's step is the first not to realize its node; and the frame invariant now
holds a temporary's targets outside its activation (`passedRefsOutside`), so
the frame does not agree at the transfer's node. -/

/-- `main` calls `f(true, &x, initial)`. Then `f` forms `r = &k` and transfers to
`f(false, &p^, 7)`, leaving `k` in scope to its return. -/
def transferWithK (initial : Nat) : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (B "x"), .own (lit (u initial))] [] none false] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "u64", .ref), ("k", "u64", .own)],
      locals := [("r", "u64", .ref), ("alias", "u64", .ref)],
      row := [rowReads "p"],
      nodes := [
        nd [.branch (B "more")] [1, 4],
        nd [.formRef "r" (B "k")] [2],
        nd [.formRef "alias" (via "r"),
          .call 1 [.own (lit (bool false)), .ref (via "p"), .own (lit (u 7))] [] none true,
          .scopeExit [["r", "alias"], ["more", "p"]]] [3],
        nd [.transfer 1 3] [],
        nd [.scopeExit [["more", "p"]]] [5],
        nd [retUnit] []] }] }

def ownParamTransfer : Lowered := transferWithK 5

/-- At the transfer the reference parameter `p` still needs its ordinary
write. The scalar parameter `k` can take its argument by a claim, including
one with no update when it already holds that value. -/
def claimTransfersValue : Lowered :=
  { ownParamTransfer with patch := [((1, 3), claimWholeWrite "k" true)] }

def claimKeepsScalarParameter : Lowered :=
  { transferWithK 7 with patch := [((1, 3), claimWholeWrite "k" false)] }

/-- Check the actual claim and the captured argument so an unapplied row
patch cannot make the positive control pass. -/
def scalarClaimAtTransfer (L : Lowered) (initial : Nat) (written : Option Nat) : Bool :=
  match stepAt L (1, 3) with
  | some (m, f, .ok store evs (.goto (1, 0))) =>
    let k := Place.binding f.act "k"
    (m.store.get? k).map natOf == some initial &&
      (m.store.get? (Place.binding f.act (tempName "arg" 2))).map natOf == some 7 &&
      (store.get? k).map natOf == some 7 &&
      evs.any fun
        | .access a v => a.claim && a.place == k && v.map natOf == written
        | _ => false
  | _ => false

#guard premisesHold claimTransfersValue && scalarClaimAtTransfer claimTransfersValue 5 (some 7)
#eval expectEq "a claim updates a scalar parameter at a transfer"
  ((checkRun claimTransfersValue).findings, (checkRun claimTransfersValue).exit) ([], some 0)
#guard premisesHold claimKeepsScalarParameter && scalarClaimAtTransfer claimKeepsScalarParameter 7 none
#eval expectEq "a claim keeps an equal scalar parameter at a transfer"
  ((checkRun claimKeepsScalarParameter).findings, (checkRun claimKeepsScalarParameter).exit) ([], some 0)

/-- `ownParamTransfer` with its tail call writing into `p`'s argument
temporary the reference to `k` it read from `r`. -/
def copiedTailRef : Lowered :=
  { ownParamTransfer with
    patch := [((1, 2), patchRow (fun p v =>
      match p.root with
      | .binding a x => if x == tempName "arg" 1 then .ref (Place.binding a "k") else v
      | _ => v) id)] }

#guard premisesHold ownParamTransfer
#eval expectEq "ownParamTransfer's run"
  ((checkRun ownParamTransfer).findings, (checkRun ownParamTransfer).exit) ([], some 0)
#eval expectEq "copiedTailRef's first unrealized step" (firstUnrealized copiedTailRef)
  (some "function 1 node 2: what it leaves")
#guard ((checkRunUntil copiedTailRef (· == (1, 2))).of "FrameAgrees").isEmpty
#eval expectEq "copiedTailRef's first frame disagreement"
  ((checkRun copiedTailRef).of "FrameAgrees").head? (some "function 1 node 3")
#eval expectEq "copiedTailRef's references valid by the analysis and not by the trace"
  ((checkRun copiedTailRef).of "StaticValidityIsRefValid") []

/-! ## A tail argument copied from an empty range of the activation's own storage

`GotoStepAgrees` and `StaticValidityIsRefValid`. As `copiedTailRef`, with a
range of no element: `emptyRangeTransfer` forms `r = &x[0..0]` over its own
parameter `x`, so `r` holds the base `x` and no
element place. `copiedTailRange`'s tail call writes that range into `p`'s
argument temporary. A range of no element selects no place, so no clause on
what a temporary selects reads it, and the transfer writes `x` after it binds
`p`, which ends by the trace a range whose base is `x` [REF-2]. As for
`copiedTailRef`, the tail call's step is now the first not to realize its
node, and the frame does not agree at the transfer's node: the temporary's
base is a binding of its own activation (`passedRefsOutside`). -/

def emptyRangeTransfer : Lowered :=
  { prog := [{
      locals := [("y", "Paged<u64>", .own)],
      nodes := [
        nd [.init "y" (.leaf (lit (full [u 1])))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (at_ "y" [.page "Paged<u64>" 0]),
          .own (lit (full []))] [] none false] [2],
        nd [.scopeExit [["y"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "Range<u64>", .ref), ("x", "Paged<u64>", .own)],
      locals := [("r", "Range<u64>", .ref), ("alias", "Range<u64>", .ref)],
      row := [rowReads "p"],
      nodes := [
        nd [.branch (B "more")] [1, 4],
        nd [.formRange "r" (B "x") 0 0] [2],
        nd [.formRef "alias" (via "r"),
          .call 1 [.own (lit (bool false)), .ref (via "p"), .own (lit (full []))] [] none true,
          .scopeExit [["r", "alias"], ["more", "p", "x"]]] [3],
        nd [.transfer 1 3] [],
        nd [.scopeExit [["more", "p", "x"]]] [5],
        nd [retUnit] []] }],
    facts := [(1, .le 0 0), (1, .leLen 0 (B "x"))] }

def copiedTailRange : Lowered :=
  { emptyRangeTransfer with
    patch := [((1, 2), patchRow (fun p v =>
      match p.root with
      | .binding a x => if x == tempName "arg" 1 then .range (Place.binding a "x").run [] else v
      | _ => v) id)] }

#guard premisesHold emptyRangeTransfer
#eval expectEq "a legitimate empty range before a tail transfer"
  ((checkRun emptyRangeTransfer).findings, (checkRun emptyRangeTransfer).exit) ([], some 0)
#eval expectEq "copiedTailRange's first unrealized step" (firstUnrealized copiedTailRange)
  (some "function 1 node 2: what it leaves")
#guard ((checkRunUntil copiedTailRange (· == (1, 2))).of "FrameAgrees").isEmpty
#eval expectEq "copiedTailRange's first frame disagreement"
  ((checkRun copiedTailRange).of "FrameAgrees").head? (some "function 1 node 3")
#eval expectEq "copiedTailRange's invalid reference"
  ((checkRun copiedTailRange).of "StaticValidityIsRefValid").head? (some "function 1 node 0: p")

/-! ## A tail argument that is a joined reference, written with the other branch's target

`GotoStepAgrees`, a check of a premise. `joinedTailRef`'s `f` binds `r = &p^`
on one edge and `r = &q^` on the other, and its tail call passes `&r^` for
`p`. The run takes the first edge, so `r` holds `main`'s `x`.
`otherBranchTemporary`'s tail call writes into `p`'s argument temporary the
place the other edge would have bound, `main`'s `y`. A tail call's temporary
takes a reference that one of its argument's locations selects
(`transferBindMatches`), and after the join `r` has both locations, so the clause
alone admitted the step; the temporary now holds what the argument's place
names in the store the step leaves (`tailArgsHeld`), `main`'s `x`, so the tail
call's step is the first not to realize its node. Every frame agrees
throughout: the clause is owed to REF-1, and no statement about the frames'
agreement is false of the run. -/

/-- `main` calls `f(true, &x, &y)`; `f` binds `r` to `&p^` or `&q^` and
transfers to `f(false, &r^, &q^)`. -/
def joinedTailRef : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .init "y" (.leaf (lit (u 2)))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (B "x"), .ref (B "y")] [] none false] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "u64", .ref), ("q", "u64", .ref)],
      locals := [("r", "u64", .ref)],
      row := [rowReads "p", rowReads "q"],
      nodes := [
        nd [.branch (B "more")] [1, 6],
        nd [.branch (B "more")] [2, 3],
        nd [.formRef "r" (via "p")] [4],
        nd [.formRef "r" (via "q")] [4],
        nd [.call 1 [.own (lit (bool false)), .ref (via "r"), .ref (via "q")] [] none true,
          .scopeExit [["r"], ["more", "p", "q"]]] [5],
        nd [.transfer 1 3] [],
        nd [.scopeExit [["more", "p", "q"]]] [7],
        nd [retUnit] []] }] }

/-- `joinedTailRef` with its tail call writing into `p`'s argument temporary
a reference to `main`'s `y`, the target of the edge the run did not take. -/
def otherBranchTemporary : Lowered :=
  { joinedTailRef with
    patch := [((1, 4), patchRow (fun p v =>
      match p.root with
      | .binding _ x => if x == tempName "arg" 1 then .ref (Place.binding ([], 0) "y") else v
      | _ => v) id)] }

#guard premisesHold joinedTailRef
#eval expectEq "joinedTailRef's run" ((checkRun joinedTailRef).findings, (checkRun joinedTailRef).exit) ([], some 0)
#eval expectEq "otherBranchTemporary's first unrealized step" (firstUnrealized otherBranchTemporary)
  (some "function 1 node 4: what it leaves")
#guard ((checkRun otherBranchTemporary).of "FrameAgrees").isEmpty
#guard (match stepAt otherBranchTemporary (1, 5) with
  | some (_, f, .ok store _ (.goto (1, 0))) =>
    (match store.root? (.binding f.act "p") with
     | some (.ref q _) => q == Place.binding ([], 0) "y"
     | _ => false)
  | _ => false)

/-! ## A creation in a callee while its caller holds a reference

`CreateStepAgrees`, a run that is clean. `main` holds `r = &x` across its call
of `f(&x)`, which creates a shared object from the value it reads through `p`
and binds the handle to `h`; `main` then reads through `r`. Both frames agree
at every step, the creation's and the step after it included. -/

def createBelowCaller : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("r", "u64", .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.call 1 [.ref (B "x")] [] none false] [3],
        nd [.init "seen" (.leaf (bare (via "r")))] [4],
        nd [.scopeExit [["x", "r", "seen"]]] [5],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)],
      locals := [("h", "Shared", .own)],
      row := [rowReads "p"],
      nodes := [
        nd [.share "h" (.leaf (bare (via "p"))) "u64"] [1],
        nd [.scopeExit [["h", "p"]]] [2],
        nd [retUnit] []] }] }

#guard premisesHold createBelowCaller
#eval expectEq "createBelowCaller's run"
  ((checkRun createBelowCaller).findings, (checkRun createBelowCaller).exit) ([], some 0)

/-- `CreateKeepsSuspended`'s conclusion at `createBelowCaller`'s creation: at
the machine the creation's step leaves, the first at `f`'s node 1, the
frames that wait below `f` agree, judged with the stack of the creation's
step and `f` as it was there, by the checks `stackChecks` makes of a waiting
frame, and there is such a frame. -/
def createKeepsCallers : Bool :=
  match rootFrame (checkRunUntil createBelowCaller (· == (1, 0))).machine with
  | some (st, f) =>
    match st.frames with
    | _ :: callers =>
      f.point == (1, 0) && !callers.isEmpty &&
        (stackChecks createBelowCaller [] (checkRunUntil createBelowCaller (· == (1, 1))).machine st.frames
          callers f.dests [] (some f)).isEmpty
    | [] => false
  | none => false

#guard createKeepsCallers

/-- The findings `createKeepsCallers` looks for, with `main`'s `r` moved from
`x` to the handle's binding in the callee, a newer activation no reference of
a waiting frame can reach: the creation's writes keep a waiting frame because
nothing it holds reaches them. -/
def callerNamesHandle : Option (List Finding) := do
  let (st, f) ← rootFrame (checkRunUntil createBelowCaller (· == (1, 0))).machine
  let _ :: callers := st.frames | none
  let [g] := callers | none
  let m := (checkRunUntil createBelowCaller (· == (1, 1))).machine
  let r := Root.binding g.act "r"
  guard (m.store.root? r == some (.ref (Place.binding g.act "x")))
  let moved := { m with store := m.store.setRoot r (some (.ref (Place.binding f.act "h"))) }
  return stackChecks createBelowCaller [] moved st.frames callers f.dests [] (some f)

/- `main`'s own agreement refuses it at the node it waits at, and what the
callee may write does not. -/
#eval expectEq "a waiting reference to the new handle" callerNamesHandle
  (some [("FrameAgrees", "function 0 node 3")])

/-! ## A binder that writes a binding a reference names a place under

`RowEventsAgree` and `StaticValidityIsRefValid`, as `reinit`.
`destructureReinit` initializes `x`, forms `r = &x.0` and destructures `h` with
its field bound to `x` again. The binder writes the whole of `x`, a proper
prefix of the place `r` holds, which ends `r` by the trace, and the analysis
gave a binder `bind` alone and kept `r` valid; every step realizes its node.
The analysis now gives a binder a write of its whole binding, as it does every
binding an event initializes, and ends `r`. -/

/-- `x` initialized, `r = &x.0`, then `h` destructured with `x` bound to its
field. -/
def destructureReinit : Lowered :=
  { prog := [{
      locals := [("x", "Box<u64>", .own), ("h", "Holder", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (boxed (u 1)))), .init "h" (.agg false 0 [lit (boxed (u 2))])] [1],
        nd [.formRef "r" (at_ "x" [.field 0])] [2],
        nd [.destructure (mv (B "h")) [("x", 0)] []] [3],
        nd [.scopeExit [["x", "h", "r"]]] [4],
        nd [retStatus 0] []] }] }

#guard premisesHold destructureReinit
#eval expectEq "destructureReinit's unrealized steps" ((checkRun destructureReinit).of "realizes") []
#eval expectEq "destructureReinit: r valid on entry to node 3" (validAt destructureReinit 0 3 "r") false
#eval expectEq "destructureReinit's frames that do not agree" ((checkRun destructureReinit).of "FrameAgrees") []
#eval expectEq "destructureReinit's reference valid by the analysis and not by the trace"
  ((checkRun destructureReinit).of "StaticValidityIsRefValid") []

/-! ## The nodes a program's formedness refuses, for each event that writes a
reference variable's binding with a value

`unformedNodes` lists the reached nodes `nodeFormed` refuses. Beside the four
programs above that write a value into `r`, `selectIntoRefVar` binds `r` to a
payload field of an own-place selection, `updateIntoRefVar` commits an atomic
update to `r` written with no step, and `shareIntoRefVar` binds a shared
object's handle to `r`, declared a reference variable of the handle's type.
The mirror form, a formation bound to an own-mode binding, is refused by the
typing of formations (`evTyped`): `formIntoOwn`. Before `nodeFormed` asked it
of the bindings an event writes, it refused only the node after the write,
where `r` is live, and only where the event makes `r` live: an initialization,
a removal, a binder and a creation, not an assignment, an exchange or an
update. It now refuses the node of the writing event in every one. -/

/-- `r = &x`, then `e` selected on its variant 0 with `r` bound to field 0. -/
def selectIntoRefVar : Lowered :=
  { prog := [{
      locals := [("e", "E", .own), ("x", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "e" (.agg false 0 [lit (u 1), lit (u 2)]), .init "x" (.leaf (lit (u 3)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.select (mv (B "e")) 0 [("r", 0)] []] [3],
        nd [.scopeExit [["e", "x", "r"]]] [4],
        nd [retStatus 0] []] }] }

/-- `r = &x`, then an atomic update of `r`, written with no step, by `f`, which
returns its `u64` argument. -/
def updateIntoRefVar : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.update (B "r") 1 [] []] [3],
        nd [.scopeExit [["x", "r"]]] [4],
        nd [retStatus 0] []] },
    { params := [("v", "u64", .own)], result := some "u64",
      nodes := [nd [.ret (some (.leaf (bare (B "v")))) none] []] }] }

/-- A shared object's handle bound to `r`, a reference variable of type
`Shared`. -/
def shareIntoRefVar : Lowered :=
  { prog := [{
      locals := [("r", "Shared", .ref)],
      nodes := [
        nd [.share "r" (.leaf (lit (u 1))) "u64"] [1],
        nd [.scopeExit [["r"]]] [2],
        nd [retStatus 0] []] }] }

/-- `y = &x` with `y` an own-mode binding. -/
def formIntoOwn : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.formRef "y" (B "x")] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] }] }

#eval expectEq "the nodes formedness refuses, of each program that writes a value into a reference variable"
  ([valueIntoRefVar, swapRefVars, initIntoRefVar, popIntoRefVar, destructureIntoRefVar, selectIntoRefVar,
    updateIntoRefVar, shareIntoRefVar].map unformedNodes)
  [[(0, 2)], [(0, 3)], [(0, 2), (0, 3)], [(0, 2), (0, 3)], [(0, 2), (0, 3)], [(0, 2), (0, 3)], [(0, 2)],
    [(0, 0), (0, 1)]]
#guard callsTyped cells updateIntoRefVar.prog && callsTyped cells shareIntoRefVar.prog
#guard !callsTyped cells formIntoOwn.prog

/-! ## Block E (#818): edges, loop heads, scope exits and owed steps

The machines a run passes, and the frames that agree at them, for the sections
below. -/

/-- The machine, and the values its run gave the captured symbols, at the
`n`th step, counting from 0, that a strand's running frame takes at point
`pt`. -/
def arrivalFrom (L : Lowered) (pt : Pt) : Nat → Nat → Machine Pt → Vals → Option (Machine Pt × Vals)
  | 0, _, _, _ => none
  | fuel + 1, n, m, vals =>
    if m.ended.isSome then none else
    let vals := stepVals L m vals
    let here := stepsAt m (· == pt)
    if here && n == 0 then some (m, vals) else
    match pick L {} m with
    | some m' => arrivalFrom L pt fuel (if here then n - 1 else n) m' vals
    | none => none

/-- The machine at the `n`th step at point `pt` of a run from its start. -/
def arrival (L : Lowered) (pt : Pt) (n : Nat := 0) : Option (Machine Pt × Vals) :=
  arrivalFrom L pt 400 n (Machine.start L) []

/-- Whether the root frame, at its `n`th step at point `pt`, agrees with the
analysis's state after node `j` of its function, and whether it agrees with
the state on entry to node `k`: the two sides of `EdgeKeepsAgreement` for the
edge from `j` to `k`, in the store and the trace of that machine. -/
def agreesAt (L : Lowered) (pt : Pt) (j k : Nat) (n : Nat := 0) : Option (Bool × Bool) :=
  match arrival L pt n, L.prog[pt.1]? with
  | some (m, vals), some b =>
    match rootFrame m with
    | some (st, f) =>
      let an := analyzeBody cells (L.pr pt.1) b
      match (an.pass.outs[j]?).bind id, (an.pass.ins[k]?).bind id with
      | some o, some a =>
        let val := valOf vals f.act
        let rel := pendingPlaces st.pending
        let ty := stackRootTy L.prog { node := fun p => some p } st.frames
        some (frameAgrees cells val m.store m.trace (ty m.store) b f.act [] rel o,
          frameAgrees cells val m.store m.trace (ty m.store) b f.act [] rel a)
      | _, _ => none
    | none => none
  | _, _ => none

/-- Whether the root frame of machine `m` agrees with the analysis's state on
entry to its node, under a valuation, but at the places whose releases its
strand owes. -/
def rootAgrees (L : Lowered) (m : Machine Pt) (val : ActId → Valuation)
    (ty : List (Frame Pt) → Store → Root → Option T := stackRootTy L.prog { node := fun p => some p }) : Bool :=
  match rootFrame m with
  | some (st, f) =>
    match L.prog[f.point.1]? with
    | some b =>
      match ((analyzeBody cells (L.pr f.point.1) b).pass.ins[f.point.2]?).bind id with
      | some a => frameAgrees cells (val f.act) m.store m.trace (ty st.frames m.store) b f.act [] (pendingPlaces st.pending) a
      | none => false
    | none => false
  | none => false

/-- Each machine a run passes, with the values the run gave the captured
symbols so far. -/
def machinesFrom (L : Lowered) : Nat → Machine Pt → Vals → List (Machine Pt × Vals)
  | 0, _, _ => []
  | fuel + 1, m, vals =>
    if m.ended.isSome then [] else
    let vals := stepVals L m vals
    match pick L {} m with
    | some m' => (m, vals) :: machinesFrom L fuel m' vals
    | none => [(m, vals)]

/-- The valuation a check of the step at point `pt` that `stepAt` takes reads:
a source occurrence's own number, and a loop head's identity the value the
run gave it for the root frame (`arriveSyms`), which a location the head
describes names. -/
def ownAt (L : Lowered) (pt : Pt) : Valuation :=
  match (machinesFrom L 400 (Machine.start L) []).find? (fun (m, _) => stepsAt m (· == pt)) with
  | some (m, vals) =>
    match rootFrame m with
    | some (_, f) => (fun
        | .at n => n
        | s => valOf vals f.act s)
    | none => Sym.own
  | none => Sym.own

/-- The machines of a run at which the root frame is at point `pt`: the
number of steps the strand owes there, and whether the frame agrees with the
analysis's state on entry to its node. -/
def trailAt (L : Lowered) (pt : Pt)
    (ty : List (Frame Pt) → Store → Root → Option T := stackRootTy L.prog { node := fun p => some p }) : List (Nat × Bool) :=
  (machinesFrom L 400 (Machine.start L) []).filterMap fun (m, vals) =>
    match rootFrame m with
    | some (st, f) => if f.point == pt then some (st.pending.length, rootAgrees L m (valOf vals) ty) else none
    | none => none

/-- Every conjunct of `firstPremisesHold` but the typing of calls and
formations (`callsTyped`). -/
def premisesButTyping (L : Lowered) : Bool :=
  accepted cells L.pr L.prog && programNodesFormed cells L.pr L.prog && programArgsApart cells L.pr L.prog &&
    tailArgsFromParams cells L.pr L.prog && (rowsMissed L).isEmpty

/-! ## A field move that reinitializes its owner

The right side moves the only field of `h`, consuming the owner [WIN-3].
The assignment initializes the complete dead binding [OWN-17, SET-1].
At node 2 the new value must still be there after the row's releases.
The first graph puts both operations in one node. Its step accesses and
releases match but the new value is missing. The second graph carries the
right side across the old release before storing it. -/

def rebuildFromField : Lowered :=
  { prog := [{
      locals := [("h", "Holder", .own)],
      nodes := [
        nd [.init "h" (.agg false 0 [lit (boxed (u 1))])] [1],
        nd [.assign (B "h") (.agg false 0 [mv (at_ "h" [.field 0])]), .scopeExit []] [2],
        nd [.scopeExit [["h"]]] [3],
        nd [retStatus 0] []] }] }

#guard accepted cells rebuildFromField.pr rebuildFromField.prog
#guard unformedNodes rebuildFromField == [(0, 1)]
#guard realizedThroughout (checkRun rebuildFromField)
#eval expectEq "premature write in the unformed graph"
  (trailAt rebuildFromField (0, 2)) [(1, true), (0, false)]

/-- A right side held across the release of the old owner. -/
def stagedRebuild : Lowered :=
  { prog := [{
      locals := [("h", "Holder", .own), ("rhs", "Holder", .own)],
      nodes := [
        nd [.init "h" (.agg false 0 [lit (boxed (u 1))])] [1],
        nd [.init "rhs" (.agg false 0 [mv (at_ "h" [.field 0])]), .scopeExit []] [2],
        nd [.assign (B "h") (.leaf (mv (B "rhs")))] [3],
        nd [.scopeExit [["h", "rhs"]]] [4],
        nd [retStatus 0] []] }] }

/-- Reuse the box twice. Each right side takes the box of the existing
owner and the next handle. The two old handles end in order, then the last
one on leaving scope. -/
def rebuildTwice (stage : Bool) : Lowered :=
  let rhs := fun x => Src.agg false 0 [mv (at_ "h" [.field 0]), mv (B x)]
  let events := if stage then [
      nd [.init "r" (rhs "b"), .scopeExit []] [5],
      nd [.assign (B "h") (.leaf (mv (B "r")))] [6],
      nd [.init "s" (rhs "c"), .scopeExit []] [7],
      nd [.assign (B "h") (.leaf (mv (B "s")))] [8]]
    else [nd [.assign (B "h") (rhs "b"), .assign (B "h") (rhs "c"), .scopeExit []] [5]]
  { prog := [{
      locals := [("a", "Shared", .own), ("b", "Shared", .own), ("c", "Shared", .own),
        ("h", "BoxHandle", .own), ("r", "BoxHandle", .own), ("s", "BoxHandle", .own)],
      nodes := [
        nd [.share "a" (.leaf (lit (u 0))) "u64"] [1],
        nd [.share "b" (.leaf (lit (u 1))) "u64"] [2],
        nd [.share "c" (.leaf (lit (u 2))) "u64"] [3],
        nd [.init "h" (.agg false 0 [lit (boxed (u 1)), mv (B "a")])] [4]] ++ events ++ [
        nd [.scopeExit [["a", "b", "c", "h", "r", "s"]]] [5 + events.length],
        nd [retStatus 0] []] }] }

/-- Moving h.0.0 leaves h.0.1 before h.1 in the declaration-order walk.
Install the new owner either in that row or after its releases. -/
def nestedRebuild (stage : Bool) : Lowered :=
  let takeBox := Ev.init "x" (.leaf (mv (at_ "h" [.field 0, .field 0])))
  let putBack := Ev.assign (B "h") (.leaf (mv (B "fresh")))
  let events := if stage then [nd [takeBox, .scopeExit []] [9], nd [putBack] [10]]
    else [nd [takeBox, putBack, .scopeExit []] [9]]
  { prog := [{
      locals := [("a", "Shared", .own), ("b", "Shared", .own), ("c", "Shared", .own),
        ("d", "Shared", .own), ("i", "BoxHandle", .own), ("j", "BoxHandle", .own),
        ("h", "NestedHandles", .own), ("fresh", "NestedHandles", .own), ("x", "Box<u64>", .own)],
      nodes := [
        nd [.share "a" (.leaf (lit (u 0))) "u64"] [1],
        nd [.share "b" (.leaf (lit (u 1))) "u64"] [2],
        nd [.share "c" (.leaf (lit (u 2))) "u64"] [3],
        nd [.share "d" (.leaf (lit (u 3))) "u64"] [4],
        nd [.init "i" (.agg false 0 [lit (boxed (u 1)), mv (B "a")])] [5],
        nd [.init "j" (.agg false 0 [lit (boxed (u 2)), mv (B "c")])] [6],
        nd [.init "h" (.agg false 0 [mv (B "i"), mv (B "b")])] [7],
        nd [.init "fresh" (.agg false 0 [mv (B "j"), mv (B "d")])] [8]] ++ events ++ [
        nd [.scopeExit [["a", "b", "c", "d", "i", "j", "h", "fresh", "x"]]] [9 + events.length],
        nd [retStatus 0] []] }] }

def checkRebuild (what : String) (L : Lowered) (ends : List Nat) : IO Unit := do
  let r := checkRun L
  expectEq what (premisesHold L, programReleasesOwners cells L.pr L.prog, r.exit,
      r.findings, r.releasedOnce, r.handleEnds)
    (true, true, some 0, [], true, ends.map (fun i => ([], i)))

#eval checkRebuild "staged owner" stagedRebuild []
#eval expectEq "frame agreement before and after releasing the old owner"
  (trailAt stagedRebuild (0, 2)) [(1, true), (0, true)]
#guard (match stepAt stagedRebuild (0, 3) with
  | some (m, f, _) =>
    match m.store.get? ⟨.binding f.act "h", [0]⟩ with
    | some (.owned v) => v == boxed (u 1)
    | _ => false
  | none => false)
#eval checkRebuild "two staged owners" (rebuildTwice true) [0, 1, 2]
#guard unformedNodes (rebuildTwice false) == [(0, 4)]
#eval checkRebuild "nested, next row" (nestedRebuild true) [0, 1, 2, 3]
#guard unformedNodes (nestedRebuild false) == [(0, 8)]

/-- Only a write of the moved field's owner at or after the move conflicts
with its pending release. A whole move leaves nothing to release. -/
private def reuseAllowed (events : List (Ev T)) : Bool :=
  let b : Body T := { locals := [("h", "Holder", .own), ("x", "Box<u64>", .own)], nodes := [] }
  releasesBeforeReuse (ctxAt cells (fun _ _ => false) b 0) events

#guard reuseAllowed [.init "h" (.agg false 0 [lit (boxed (u 1))]),
  .init "x" (.leaf (mv (at_ "h" [.field 0])))]
#guard reuseAllowed [.assign (B "h") (.leaf (mv (B "h")))]

/-- The middle field's own remaining parts come between its siblings,
also when the outer value is an enum. The last release is the owner. -/
private def middleMoveOrder (payload : Bool) : Bool :=
  let fields := ["Shared", "BoxHandle", "Shared"]
  let tc : TypeCells T := { cells with
    fields := fun t => if t == "Three" then fields else cells.fields t
    variants := fun t => if t == "Choice" then [[], fields] else cells.variants t }
  let t := if payload then "Choice" else "Three"
  let b : Body T := { locals := [("h", t, .own)], nodes := [] }
  let part : Nat → StepR T := if payload then StepR.payload 1 else StepR.field
  siblingReleases (ctxAt tc (fun _ _ => false) b 0) (at_ "h" [part 1, .field 0]) ==
    [(.path (at_ "h" [part 0]), "Shared"), (.path (at_ "h" [part 1, .field 1]), "Shared"),
     (.path (at_ "h" [part 2]), "Shared"), (bindingLoc "h", t)]

#guard middleMoveOrder false
#guard middleMoveOrder true

/-! ## A self transfer that goes on at a scope exit

The parameter was consumed by a self-tail call. The transfer gives its
argument to the parameter, but its row uses an ordinary edge instead of
restarting at entry. The state there still holds the parameter dead. -/

def transferAsExit : Lowered :=
  { prog := [{
      nodes := [
        nd [.call 1 [.own (lit (boxed (u 1)))] [] none false] [1],
        nd [retStatus 0] []] },
    { params := [("p", "Box<u64>", .own)],
      nodes := [
        nd [.call 1 [.own (mv (B "p"))] [] none true, .scopeExit [["p"]]] [1],
        nd [.transfer 1 1] [2],
        nd [retUnit] []] }],
    patch := [((1, 1), patchRow (fun _ v => v) (fun _ => .scopeExit [] [] (1, 2)))] }

#guard premisesHold transferAsExit
#eval expectEq "transfer used as a scope exit" (firstUnrealized transferAsExit) (some "function 1 node 1")
#eval expectEq "frame after the redirected transfer" ((checkRun transferAsExit).of "FrameAgrees")
  ["function 1 node 2"]

/-! ## Which reference survives a scope end

The reference changes from x to y before x leaves scope. A claim can
make the same write without recording the binding of y. The machine before
the scope exit agrees, but the scope end would invalidate the last binding
in the trace, which still names x. -/

def rebindBeforeExit : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "y" (.leaf (lit (u 1)))] [1],
        nd [.init "x" (.leaf (lit (u 2)))] [2],
        nd [.formRef "r" (B "x")] [3],
        nd [.formRef "r" (B "y")] [4],
        nd [.scopeExit [["x"]]] [5],
        nd [.scopeExit [["y", "r"]]] [6],
        nd [retStatus 0] []] }] }

def claimBeforeExit : Lowered :=
  { rebindBeforeExit with
    patch := [((0, 3), fun row => match row with
      | .write p v next => .claim p (fun _ => some v) (fun _ => next)
      | other => other)] }

#eval checkRebuild "ordinary rebinding before a scope exit" rebindBeforeExit []
#guard premisesHold claimBeforeExit
#guard trailAt claimBeforeExit (0, 4) == [(0, true)]
#eval expectEq "agreement after the claim and scope end" (trailAt claimBeforeExit (0, 5))
  [(1, false), (0, false)]
#eval expectEq "claim used to bind a reference" (firstUnrealized claimBeforeExit) (some "function 0 node 3")

/-! ## Capturing another reference read by the tail call

The reference argument is p^, but reading the scalar argument r^ also
reads r, which names y.0. Copying r into the first temporary leaves it
pointing into this activation. The transfer binds p to y.0, then overwrites
y, invalidating the new record for p [FN-10, REF-2]. -/

def captureArgs (prime : Bool) : Lowered :=
  let capture : Ev T := .call 1 [.ref (via "p"), .own (bare (B "y")),
    .own (bare (via "r")), .own (lit (bool false))] [] none true
  { prog := [{
      locals := [("x", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.call 1 [.ref (B "x"), .own (lit (strct [u 2, u 3])), .own (lit (u 0)),
          .own (lit (bool true))] [] none false] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref), ("y", "Pair", .own), ("z", "u64", .own), ("more", "bool", .own)],
      locals := [("r", "u64", .ref)],
      nodes := [
        nd [.branch (B "more")] [1, 5],
        nd [.formRef "r" (at_ "y" [.field 0])] [2],
        nd (if prime then [capture] else []) [3],
        nd [capture, .scopeExit [["p", "y", "z", "more", "r"]]] [4],
        nd [.transfer 1 4] [],
        nd [.scopeExit [["p", "y", "z", "more"]]] [6],
        nd [retUnit] []] }] }

def copiedLocalArg : Lowered :=
  { captureArgs false with patch := [((1, 3), patchRow (fun q v =>
      match q with
      | ⟨.binding a x, []⟩ => if x == tempName "arg" 0 then .ref ⟨.binding a "y", [0]⟩ else v
      | _ => v) id)] }

#eval checkRebuild "capture p while reading r" (captureArgs false) []
#guard premisesHold copiedLocalArg
#guard (match stepAt copiedLocalArg (1, 3) with
  | some (m, f, .ok store _ _) =>
    heldTargets m.store (.binding f.act "p") == [Place.binding ([], 0) "x"] &&
    heldTargets store (.binding f.act (tempName "arg" 0)) == [⟨.binding f.act "y", [0]⟩]
  | _ => false)
#guard (match stepAt copiedLocalArg (1, 4), nodeAt? cells copiedLocalArg.prog copiedLocalArg.pr 1 4,
    stepAfter copiedLocalArg (1, 4) with
  | some (m, f, .ok store _ _), some (c, _, node), some (after, g) =>
    let p := Root.binding f.act "p"
    entryHeld c store f.act node.evs && transferLeaves c m.store store f.act node.evs &&
    g.point == (1, 0) && heldTargets store p == [⟨.binding f.act "y", [0]⟩] &&
    lastBind after.trace p != lastBind m.trace p && !refValid after.trace p
  | _, _, _ => false)
#eval expectEq "a reference copied from another operand" ((checkRun copiedLocalArg).of "realizes")
  ["function 1 node 3: what it leaves"]

/-- A claim needs an old value. The first capture fills the temporaries,
so these probes exercise the shared step premises independently of the
separate release theorem's requirement that every capture lead to a transfer. -/
def claimAtCapture (i : Nat) (write : Bool) : Lowered :=
  { captureArgs true with patch := [((1, 3), claimWholeWrite (tempName "arg" i) write)] }

def checkCaptureClaim (i : Nat) (write : Bool) (expected : List Finding) : IO Unit := do
  let L := claimAtCapture i write
  let claimed := match stepAt L (1, 3) with
    | some (_, f, .ok _ evs _) =>
      let arg := Root.binding f.act (tempName "arg" i)
      (RowEvent.accesses evs).any (fun a => a.claim && a.place == ⟨arg, []⟩) &&
        !evs.any (fun | .refBind r _ _ => r == arg | _ => false)
    | _ => false
  let r := checkRun L
  expectEq s!"capture by claim at argument {i}, write = {write}"
    (premisesHold L, claimed, r.findings, r.exit) (true, true, expected, some 0)

#eval checkCaptureClaim 0 true [("realizes", "function 1 node 3")]
#eval checkCaptureClaim 0 false [("realizes", "function 1 node 3")]
#eval checkCaptureClaim 2 true []

/-- At the join, r can name either empty range, but this run picked p.
Only the base distinguishes the two references read by the capture. -/
def emptyRangeArgs : Lowered :=
  { prog := [{
      locals := [("a", "Array<u64>", .own), ("b", "Array<u64>", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1]))), .init "b" (.leaf (lit (full [u 2])))] [1],
        nd [.call 1 [.ref (at_ "a" [.range "Array<u64>" 0 0]), .ref (at_ "b" [.range "Array<u64>" 0 0]),
          .own (lit (bool true))] [] none false] [2],
        nd [.scopeExit [["a", "b"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Range<u64>", .ref), ("q", "Range<u64>", .ref), ("more", "bool", .own)],
      locals := [("r", "Range<u64>", .ref)],
      nodes := [
        nd [.branch (B "more")] [1, 6],
        nd [.branch (B "more")] [2, 3],
        nd [.formRef "r" (via "p")] [4],
        nd [.formRef "r" (via "q")] [4],
        nd [.call 1 [.ref (via "r"), .ref (via "q"), .own (lit (bool false))] [] none true,
          .scopeExit [["p", "q", "r", "more"]]] [5],
        nd [.transfer 1 3] [],
        nd [.scopeExit [["p", "q", "more"]]] [7],
        nd [retUnit] []] }],
    facts := [(0, .le 0 0), (0, .leLen 0 (B "a")), (0, .leLen 0 (B "b"))] }

def otherRangeBase : Lowered :=
  { emptyRangeArgs with patch := [((1, 4), patchRow (fun q v =>
    match q with
    | ⟨.binding _ x, []⟩ => if x == tempName "arg" 0 then .range (Place.binding ([], 0) "b").run [] else v
    | _ => v) id)] }

#eval checkRebuild "capture two empty ranges" emptyRangeArgs []
#guard (match stepAt otherRangeBase (1, 4), nodeAt? cells otherRangeBase.prog otherRangeBase.pr 1 4 with
  | some (m, f, .ok store _ _), some (_, sa, _) =>
    let b := Place.binding ([], 0) "b"
    (resolve sa (via "r")).any (fun l => locHolds cells Sym.own m.store f.act l [] (some b.run)) &&
    (m.store.root? (.binding f.act "r")).any (fun h => h.selects (.elems (Place.binding ([], 0) "a").run [])) &&
    (store.root? (.binding f.act (tempName "arg" 0))).any (fun h => h.selects (.elems b.run []))
  | _, _ => false)
#eval expectEq "capture with the other empty range's base" (firstUnrealized otherRangeBase)
  (some "function 1 node 4: what it leaves")

/-- At the join r still names p, and s can name p or q. This run took q.
The call must see the binding in effect when it reads its argument [REF-1, FN-10].
For two empty ranges only their bases distinguish the bindings. -/
def captureAtJoin (ranges : Bool) (events : List (Ev T)) : Lowered :=
  let entry : Body T := {
    locals := [("a", "u64", .own), ("b", "u64", .own)],
    nodes := [
      nd [.init "a" (.leaf (lit (u 1))), .init "b" (.leaf (lit (u 2)))] [1],
      nd [.call 1 [.ref (B "a"), .ref (B "b"), .own (lit (bool true))] [] none false] [2],
      nd [.scopeExit [["a", "b"]]] [3],
      nd [retStatus 0] []] }
  let t := if ranges then "Range<u64>" else "u64"
  let loop : Body T := {
    params := [("p", t, .ref), ("q", t, .ref), ("more", "bool", .own)],
    locals := [("r", t, .ref), ("s", t, .ref)],
    nodes := [
      nd [.branch (B "more")] [1, 6],
      nd [.formRef "r" (via "p"), .branch (B "more")] [2, 3],
      nd [.formRef "s" (via "q")] [4],
      nd [.formRef "s" (via "p")] [4],
      nd (events ++ [.scopeExit [["p", "q", "r", "s", "more"]]]) [5],
      nd [.transfer 1 3] [],
      nd [.scopeExit [["p", "q", "more"]]] [7],
      nd [retUnit] []] }
  if ranges then { emptyRangeArgs with prog := emptyRangeArgs.prog.take 1 ++ [loop] }
  else { prog := [entry, loop] }

def captureVia (x : String) : Ev T :=
  .call 1 [.ref (via x), .ref (via "q"), .own (lit (bool false))] [] none true

def rebindAtCapture (ranges before : Bool) : Lowered :=
  let bind := Ev.formRef "r" (via "s")
  let capture := captureVia "r"
  captureAtJoin ranges (if before then [bind, capture] else [capture, bind])

def chainedCapture (ranges : Bool) : Lowered :=
  captureAtJoin ranges [.formRef "r" (via "s"), .formRef "s" (via "r"), captureVia "s"]

/-- Form r through s, then optionally s through the new r. In the latter
case change just the second formation. The call reads s normally, so a
wrong s and its captured argument agree with each other [REF-1]. -/
def checkReboundCapture (ranges chain : Bool) : IO Unit := do
  let L := if chain then chainedCapture ranges else rebindAtCapture ranges true
  let label := (if ranges then "empty range" else "plain reference") ++
    (if chain then " through a second alias" else "")
  let changed := if chain then "s" else tempName "arg" 0
  let sel := fun x =>
    let q := Place.binding ([], 0) x
    if ranges then Sel.elems q.run [] else Sel.one q
  let stale : Lowered := { L with patch := [((1, 4), patchRow (fun q v =>
    match q with
    | ⟨.binding _ x, []⟩ => if x == changed then (sel "a").capture [] else v
    | _ => v) id)] }
  let observed := fun (run : Lowered) (target : String) =>
    match stepAt run (1, 4) with
    | some (m, f, .ok store _ _) =>
      let holds := fun (st : Store) x y => (st.root? (.binding f.act x)).any (·.selects (sel y))
      holds m.store "r" "a" && holds m.store "s" "b" && holds store "r" "b" &&
        holds store "s" (if chain then target else "b") &&
        holds store (tempName "arg" 0) target
    | _ => false
  expectEq (label ++ " before and after rebinding") (observed L "b", observed stale "a") (true, true)
  expectEq (label ++ " captured from the old binding") ((checkRun stale).of "realizes")
    ["function 1 node 4: what it leaves"]

#eval checkRebuild "plain reference captured after rebinding" (rebindAtCapture false true) []
#eval checkRebuild "empty range captured after rebinding" (rebindAtCapture true true) []
#eval checkRebuild "plain reference through a second alias" (chainedCapture false) []
#eval checkRebuild "empty range through a second alias" (chainedCapture true) []
#eval checkReboundCapture false false
#eval checkReboundCapture true false
#eval checkReboundCapture false true
#eval checkReboundCapture true true

-- Each formation reads its source before the write, even when rebinding
-- itself. Rebinding that source later leaves the alias unchanged.
#eval checkRebuild "r bound through itself"
  (captureAtJoin false [.formRef "r" (via "r"), captureVia "r"]) []
#eval checkRebuild "source rebound after forming the alias"
  (captureAtJoin false [.formRef "r" (via "s"), .formRef "s" (via "p"), captureVia "r"]) []
#eval checkRebuild "the middle alias keeps the first of two bindings of r"
  (captureAtJoin false [.formRef "r" (via "s"), .formRef "s" (via "r"),
    .formRef "r" (via "p"), captureVia "s"]) []

/-- Both formations read s = &b. The second overwrites r before the call
reads it, so the final store alone cannot detect either first write. -/
def bindTwiceBeforeCapture : Lowered :=
  let bind := Ev.formRef "r" (via "s")
  captureAtJoin false [bind, bind, captureVia "r"]

def replaceFirstBinding (v : Held) : Lowered :=
  { bindTwiceBeforeCapture with
    patch := [((1, 4), fun row => match row with
      | .read p k => .read p fun h =>
        match k h with
        | .write q _ next => .write q v next
        | other => other
      | other => other)] }

#eval checkRebuild "two successive bindings of r through s" bindTwiceBeforeCapture []
#eval expectEq "overwritten binding selected the other branch"
  ((checkRun (replaceFirstBinding (.ref (Place.binding ([], 0) "a")))).of "realizes")
  ["function 1 node 4: what it leaves"]
#eval expectEq "overwritten binding recorded no reference"
  ((checkRun (replaceFirstBinding (.owned (u 1)))).of "realizes")
  ["function 1 node 4: what it leaves"]

-- The node's form refuses a binding after a self-tail call in its node,
-- since only scope exits follow such a call [FN-10] (`tailCallEnds`). A
-- tail call's reference arguments are resolved in the store its row
-- leaves, so the step that rebinds the source of a completed capture does
-- not realize its node either.
#eval show IO Unit from do
  let L := rebindAtCapture false false
  let r := checkRun L
  expectEq "capture before rebinding" (premisesHold L, unformedNodes L, r.findings, r.exit)
    (false, [(1, 4)], [("realizes", "function 1 node 4: what it leaves")], some 0)

/-- Both calls use the same argument temporaries. Between them the source
of the first argument changes: r from p's target to q's, or s, which the
join lets name either, from q's to p's. Replaying the first capture at the
second write hands p the first target, even though the second call read
the other one [REF-1, FN-10]. The node's form refuses several preparations
in one node (`tailCallEnds`); realization, judged apart from it, checks each
at its own writes. The stale second write
fails what the step leaves. A correct second write also fails it when the
new target of r lies outside the locations r had at the first call. No
source return holds two preparations. -/
def checkRepeatedCapture (alias stale : Bool) : IO Unit := do
  let x := if alias then "s" else "r"
  let rebind : Ev T := if alias then .formRef "s" (via "p") else .formRef "r" (via "q")
  let capture := captureVia x
  let L := captureAtJoin false [capture, rebind, capture]
  let a := Place.binding ([], 0) "a"
  let b := Place.binding ([], 0) "b"
  let (first, second) := if alias then (b, a) else (a, b)
  let arg := tempName "arg" 0
  let run := if stale then { L with patch := [((1, 4), patchRow (fun q v =>
    match q with
    | ⟨.binding _ y, []⟩ => if y == arg then .ref first else v
    | _ => v) id)] } else L
  let target := if stale then first else second
  let label := (if alias then "repeated capture through s" else "repeated capture through r") ++
    (if stale then " with stale target" else " with new target")
  let observed := match stepAt run (1, 4), stepAfter run (1, 5) with
    | some (m, f, .ok store rows _), some (after, g) =>
      let tmp := Root.binding f.act arg
      let writes := rows.filterMap fun
        | .refBind r ts ⟨none, []⟩ => if r == tmp then some ts else none
        | _ => none
      heldTargets m.store (.binding f.act x) == [first] &&
        heldTargets store (.binding f.act x) == [second] && writes == [[first], [target]] &&
        heldTargets store tmp == [target] && g.point == (1, 0) &&
        heldTargets after.store (.binding g.act "p") == [target]
    | _, _ => false
  let report := checkRun run
  expectEq (label ++ " through handoff")
    (accepted cells run.pr run.prog, tailCallsTransfer run.prog, observed, report.exit)
    (true, false, true, some 0)
  expectEq label (premisesHold run, unformedNodes run, report.of "realizes")
    (false, [(1, 4)], if stale || !alias then ["function 1 node 4: what it leaves"] else [])

#eval checkRepeatedCapture false true
#eval checkRepeatedCapture false false
#eval checkRepeatedCapture true true
#eval checkRepeatedCapture true false

/-- A claim can still replace a scalar while the same node binds r to y. -/
def scalarBesideRef : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .init "y" (.leaf (lit (u 3)))] [1],
        nd [.formRef "r" (B "y"), .assign (B "x") (.leaf (lit (u 2))), .scopeExit []] [2],
        nd [.scopeExit [["x", "y", "r"]]] [3],
        nd [retStatus 0] []] }],
    patch := [((0, 1), claimWholeWrite "x" true)] }

#guard (match stepAt scalarBesideRef (0, 1) with
  | some (m, f, .ok store evs _) =>
    let x := Place.binding f.act "x"
    (m.store.get? x).map natOf == some 1 && (store.get? x).map natOf == some 2 &&
      (RowEvent.accesses evs).any (fun a => a.claim && a.place == x) &&
      evs.any (fun
        | .refBind r ts _ => r == .binding f.act "r" && ts == [Place.binding f.act "y"]
        | _ => false)
  | _ => false)
#eval checkRebuild "scalar claim beside a reference binding" scalarBesideRef []

/-! ## A referent step on an owned root

Moving h.0 consumes h. Writing h^.1 then bypasses the liveness test of
the owned binding. The reference would still name h.1 when its release runs.
The program form refuses the referent step, and the check of the sources
the step forms refuses the step too. -/

def deadReferent : Lowered :=
  { prog := [{
      locals := [("h", "Outer", .own), ("i", "Inner", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "h" (.agg false 0 [lit (strct [u 1]), lit (u 2)])] [1],
        nd [.init "i" (.leaf (mv (at_ "h" [.field 0]))),
            .formRef "r" (via "h" [.field 1]), .scopeExit []] [2],
        nd [.scopeExit [["h", "i", "r"]]] [3],
        nd [retStatus 0] []] }] }

#guard accepted cells deadReferent.pr deadReferent.prog
#eval expectEq "step forming the referent step on a consumed owner"
  ((checkRun deadReferent).of "realizes") ["function 0 node 1: what it forms"]
#eval expectEq "use of the sibling after a field move" (trailAt deadReferent (0, 2))
  [(2, true), (1, false), (0, false)]
#eval expectEq "referent step on a consumed owner" (premisesHold deadReferent) false

/-! ## Passing a reference after the owner has been released

The callee's row does not reach p. Neither passing the reference nor
executing the body reads its target, but the new frame still needs it.
The program's form does not judge an argument's referent steps. The check
of what the step leaves refuses the step. Call typing refuses the argument
too, whose referent step goes through the owned binding `h`
(`argumentReferentTyped`, #930). -/

def referentArg (update dead : Bool) : Lowered :=
  let arg : Arg T := .ref (if dead then via "h" [.field 1] else via "r")
  let call : Ev T := if update then .update (B "n") 1 [arg] []
    else .call 1 [.own (lit (u 0)), arg] [] (some "n") false
  { prog := [{
      locals := [("h", "Outer", .own), ("i", "Inner", .own), ("r", "u64", .ref),
                 ("x", "u64", .own), ("n", "u64", .own)],
      nodes := [
        nd [.init "h" (.agg false 0 [lit (strct [u 1]), lit (u 2)]), .init "x" (.leaf (lit (u 3)))] [1],
        nd [.init "i" (.leaf (mv (at_ "h" [.field 0]))), .scopeExit []] [2],
        nd ([.formRef "r" (B "x")] ++ if update then [.init "n" (.leaf (lit (u 0)))] else []) [3],
        nd [call] [4],
        nd [.scopeExit [["h", "i", "r", "x", "n"]]] [5],
        nd [retStatus 0] []] },
    { params := [("v", "u64", .own), ("p", "u64", .ref)], result := some "u64",
      nodes := [nd [.ret (some (.leaf (bare (B "v")))) none] []] }] }

def checkReferentArg (update : Bool) : IO Unit := do
  let L := referentArg update true
  let r := checkRun L
  let label := if update then "update" else "call"
  expectEq (label ++ " passes a missing field") (accepted cells L.pr L.prog, premisesMissed L,
    r.of "realizes", (r.of "FrameAgrees").head?, (r.of "ValidReferenceExists").head?)
    (true, ["callsTyped"], ["function 0 node 3: what it leaves"], some "function 1 node 0",
      some "function 1 node 0: p")
  expectEq (label ++ " through a dead owner") (premisesHold L, unformedNodes L) (false, [])
  checkRebuild (label ++ " through a valid alias") (referentArg update false) []

#eval checkReferentArg false
#eval checkReferentArg true

/-! ## A successor edge that does not go forward

`EdgeKeepsAgreement` and `ConsumedNotReused`. Node 1 moves `x` and names itself
as its successor. Its state on entry joins its forward predecessors only
(`preds`), so it holds `x` live, while the state after it does not: on the
edge from node 1 to itself the frame agrees with the state after the node and
not with the state on entry, and at its second step there `x` is live by the
judgment and holds no value. Every step realizes its node. The program's form
now requires a successor to be a later node and a backedge to return to a node
not after its own (`Body.edgesFormed`, a conjunct of `programFormed`), which
the program does not meet. -/

/-- `x` initialized, then `y = move x` in a node that is its own successor. -/
def backSucc : Lowered :=
  { prog := [{
      locals := [("x", "Box<u64>", .own), ("y", "Box<u64>", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
        nd [.init "y" (.leaf (mv (B "x")))] [1]] }] }

#guard firstPremisesHold backSucc
#guard realizedThroughout (checkRun backSucc)
#guard agreesAt backSucc (0, 1) 1 1 1 == some (true, false)
#guard (checkRun backSucc).of "ConsumedNotReused" == ["function 0 node 1: x"]
#guard !backSucc.prog.all (·.edgesFormed)

/-! ## A reference variable bound on one edge into a join

`EdgeKeepsAgreement` and `StaticValidityIsRefValid`. `r` is bound on the
branch's true edge only, and the run takes the false edge. `joinHolders` kept
a holder that one input lacks valid, so the edge into the join agreed with the
state after its node and not with the join's, and `r` was valid by the
analysis at the join and not by the trace. A holder an edge into a join does
not bind is now not valid there (`unboundOnEdge`) [REF-1]. -/

/-- A branch on `c`, false, whose true edge forms `r = &x`, then the join. -/
def oneSided : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("c", "bool", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.init "c" (.leaf (lit (bool false)))] [2],
        nd [.branch (B "c")] [3, 4],
        nd [.formRef "r" (B "x")] [4],
        nd [.scopeExit [["x", "c", "r"]]] [5],
        nd [retStatus 0] []] }] }

#guard premisesHold oneSided
#guard !validAt oneSided 0 4 "r"
#guard realizedThroughout (checkRun oneSided)
#guard ((checkRun oneSided).of "StaticValidityIsRefValid").isEmpty
#guard ((checkRun oneSided).of "FrameAgrees").isEmpty
#guard agreesAt oneSided (0, 4) 2 4 == some (true, true)

/-! ## A reference variable that leaves scope on a backedge

`ScopeExitStepAgrees`, `EdgeKeepsAgreement` and `StaticValidityIsRefValid`.
`r` is in scope at the loop's head, and the body's scope exit names it.
`headerHolders` left a head's holder that a backedge's state lacks as it was,
so the head's frames agreed until the body's scope exit and not after, and `r`
was valid by the analysis and not by the trace at the head and after the
loop. A backedge whose state does not bind a variable now delivers it with no
location and not valid (`unboundOnEdge`), by the rule the fold has for a
backedge's holder [REF-1]. -/

/-- `r = &x`, then a loop whose body ends `r`'s scope before its backedge. -/
def exitedInLoop : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("more", "bool", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "r" (B "x")] [3],
        nd [.branch (B "more")] [4, 5],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit [["r"]]] [] (some 3),
        nd [.scopeExit [["x", "more"]]] [6],
        nd [retStatus 0] []] }] }

#guard premisesHold exitedInLoop
#guard !validAt exitedInLoop 0 3 "r" && !validAt exitedInLoop 0 5 "r"
#guard realizedThroughout (checkRun exitedInLoop)
#guard ((checkRun exitedInLoop).of "StaticValidityIsRefValid").isEmpty
#guard ((checkRun exitedInLoop).of "FrameAgrees").isEmpty
#guard agreesAt exitedInLoop (0, 2) 4 3 == some (true, true)
#guard trailAt exitedInLoop (0, 3) == [(0, true), (1, true), (0, true)]

/-! ## A range reference carried around a loop that slices it again

`EdgeKeepsAgreement`. `part = &a[0..4]` enters a loop that sets
`part = &part^[1..3]`. The head's summary of `part` is a cover whose anchor
`a[ι0..ι1]`, the entering range with the head's identities [REF-1], selects
the range's elements, and a range selected below them keeps the base `a`
(`selStep`). `locHolds` asked that a place the anchor selects cover that base,
which no element does, so the edge into the head did not keep agreement, and
the rebinding's step was the first that did not realize its node, by what it
leaves. A cover now holds a range whose base is the base of its anchor's own
range. The first round of the summaries asks REF-4's bound of the re-slice of
the head's path `a[ι0..ι1]`, which the facts state over the identities. -/

/-- `part = &a[0..4]`, then a loop that sets `part = &part^[1..3]`. -/
def resliced : Lowered :=
  { prog := [{
      locals := [("a", "Array<u8>", .own), ("more", "bool", .own), ("part", "Array<u8>", .ref)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [.int 8 false 0, .int 8 false 0, .int 8 false 0, .int 8 false 0])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRange "part" (B "a") 0 4] [3],
        nd [.branch (B "more")] [4, 5],
        nd [.assign (B "more") (.leaf (lit (bool false))), .formRange "part" (via "part") 1 3, .scopeExit []] []
          (some 3),
        nd [.scopeExit [["a", "more", "part"]]] [6],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 4), (0, .leLen 4 (B "a")), (0, .le 1 3),
      (0, .leLen 3 (at_ "a" [headRange 3 "part" (.binding "a") "Array<u8>"])), (0, .leLen 3 (via "part"))] }

#guard premisesHold resliced
#guard firstUnrealized resliced == none
#guard ((checkRun resliced).of "StaticValidityIsRefValid").isEmpty
#guard ((checkRun resliced).of "FrameAgrees").isEmpty
#guard agreesAt resliced (0, 3) 2 3 == some (true, true)

/-! ## Agreement at a loop head after rebinding a reference

`EdgeKeepsAgreement` takes any store and trace, with no run premise. On a
backedge to node `h` from that node itself, check the graph and both states
of the edge with `r` holding the constant `Y`. -/

def rebindEdge (b : Body T) (h : Nat) (extra : Root × Held) : Option (Bool × Bool) := do
  let L : Lowered := { prog := [b] }
  let R : Realized Lowered Pt T := ⟨L, {}, cells, L.pr, L.prog, { node := some }, fun _ _ => ringVal⟩
  guard (accepted cells L.pr L.prog && programFormed cells L.pr L.prog)
  let node ← b.nodes[h]?
  guard (node.back == some h)
  let y : Place := ⟨.constant "Y", []⟩
  let r := Root.binding oneAct "r"
  let st : Store := { roots := [(r, .ref y), (.constant "Y", .owned (u 1)), extra], acts := [oneAct] }
  let trace : History := #[⟨[], .refBind r [y] ⟨none, []⟩, [], false⟩]
  let agrees := frameAgrees cells ringVal st trace (fun _ => none) b oneAct [] []
  return (agrees (← R.outAt 0 h), agrees (← R.stateAt 0 h))

/-- The backedge rebinds a parameter whose entry target was `X`. -/
def rebindAtEntry : Body T :=
  { params := [("r", "u64", .ref)],
    nodes := [nd [.formRef "r" ⟨.constant "Y", []⟩] [] (some 0)] }

#guard rebindEdge rebindAtEntry 0 (.binding oneAct (entryName "r"), .ref ⟨.constant "X", []⟩) ==
  some (true, true)

/-- The head joins `X` and `X^`. A referent step left in a resolved path
can select a different root from the one its common prefix names. -/
def rebindAcrossRoots : Body T :=
  { locals := [("r", "u64", .ref)],
    nodes := [nd [.formRef "r" ⟨.constant "X", []⟩] [1],
              nd [.formRef "r" ⟨.constant "X", [.deref]⟩] [] (some 1)] }

#guard accepted cells (fun _ _ _ => false) [rebindAcrossRoots]
#guard !programFormed cells (fun _ _ _ => false) [rebindAcrossRoots]
#guard rebindEdge { rebindAtEntry with nodes := [nd [.formRef "r" (via "r")] [] (some 0)] } 0
  (.binding oneAct (entryName "r"), .ref ⟨.constant "Y", []⟩) == some (true, true)

/-- Isolate the path condition from the type and bounds of the selected
elements. Only the leading step through the reference parameter resolves. -/
def bindingFormed (e : Ev T) : Bool :=
  nodeFormed { tc := cells, pr := fun _ _ => false, body := rebindAtEntry, node := 0 } {} [e]

#guard !bindingFormed (.formRange "s" (via "r" [.deref]) 0 1)
#guard !bindingFormed (.selectRef (via "r" [.field 0, .deref]) 0 [("s", 0)])
#guard bindingFormed (.formRange "s" (via "r") 0 1)
#guard bindingFormed (.selectRef (via "r" [.field 0]) 0 [("s", 0)])

-- A range, a selection and an end take each project one more step
-- than their base spells. A bare reference argument has no such step.
#guard !bindingFormed (.formRange "s" (B "r") 0 1)
#guard !bindingFormed (.selectRef (B "r") 0 [("s", 0)])
#guard (let b := { rebindAtEntry with locals := [("x", "u64", .own)] }
        let formed := fun p => nodeFormed (ctxAt cells (fun _ _ => false) b 0) {} [.pop p "x"]
        !formed (B "r") && formed (via "r"))
#guard !bindingFormed (.swap (at_ "r" [.field 0]) (via "r" [.field 1]))
#guard bindingFormed (.swap (via "r" [.field 0]) (via "r" [.field 1]))
#guard bindingFormed (.call 0 [.ref (B "r")] [] none false)

/-! ## A reference to the temporary an assignment displaces its old value into

`OwedStepAgrees` and `StaticValidityIsRefValid`. `r = &$old0` names the
binding a later assignment's step puts the displaced value in, which the
step's control releases; no judgment ends a reference to a binding the body
does not declare. The frame agrees at the machine that owes the temporary's
release and not after it. The temporary has no declared root type, so
both the source check at formation and block G's typing of formations
(`callsTyped`, #820) fail. The machine reserves `$old0` for a binding,
so the program also fails block F's names premise (`namesFormed`, #819).
The frame invariant's typed positions, which block F's part 1 added,
refuse `r` at every machine, since `$old0` has no declared type; the trail of
block E's defect is read with it given `r`'s type (`oldAsBox`). -/

/-- `r` names the displaced-value temporary, then `b` is assigned. -/
def tempRef : Lowered :=
  { prog := [{
      locals := [("b", "Box<u64>", .own), ("r", "Box<u64>", .ref)],
      nodes := [
        nd [.init "b" (.leaf (lit (boxed (u 1))))] [1],
        nd [.formRef "r" (B (tempName "old" 0))] [2],
        nd [.assign (B "b") (.leaf (lit (boxed (u 2)))), .scopeExit []] [3],
        nd [.scopeExit [["b", "r"]]] [4],
        nd [retStatus 0] []] }] }

#guard premisesButTyping tempRef && tempRef.prog.all (·.edgesFormed)
#eval expectEq "tempRef's undeclared source" ((checkRun tempRef).of "realizes")
  ["function 0 node 1: what it forms"]
/-- The roots' types of the strand, with the displaced-value temporary given
`Box<u64>`. -/
def oldAsBox (frames : List (Frame Pt)) (store : Store) (r : Root) : Option T :=
  match r with
  | .binding _ x =>
    if x == tempName "old" 0 then some "Box<u64>" else stackRootTy tempRef.prog { node := fun p => some p } frames store r
  | r => stackRootTy tempRef.prog { node := fun p => some p } frames store r

#guard trailAt tempRef (0, 3) oldAsBox == [(1, true), (0, false)]
#guard (trailAt tempRef (0, 3)).head? == some (1, false)
#guard (checkRun tempRef).of "StaticValidityIsRefValid" == ["function 0 node 3: r"]
#guard premisesMissed tempRef == ["callsTyped", "namesFormed"]

/-! ## A formation that captures its index again

`FramesAgree`. `r = &y` enters the loop, whose body forms `r = &x[i]`. The
head's summary adds the root `x` with the path `x[i]`, whose index the head
gives its opaque identity `ι`, of loop 6, holder `r`, a path of one index step
and endpoint 0 [REF-1], so the head describes `r` as `y` or `x[ι]`. The
formation captures `i` again in the next iteration, while `r` holds the
element the last one selected; no reference valid on entry to the formation's
node names the formation's symbol (`heldSymsAt`), and `ι` takes on each
arrival at the head the index of what `r` holds (`CapturesKept`), so the run
is clean. Before the head had the identities its summary kept the
formation's symbol: at the formation's second step the frame did not agree
under the run's valuation, one valuation of a machine and a frame could not
give both values, and the premise that a captured symbol keeps its value was
false of the run at both of the formation's steps. That is the defect part
L4's block D (#817) found in `Realized.val`. -/

/-- `r = &y`, then a loop that forms `r = &x[i]` twice, with `i` 0 and 1. -/
def recaptured : Lowered :=
  { prog := [{
      locals := [("x", "Array<u64>", .own), ("y", "u64", .own), ("i", "u64", .own), ("more", "bool", .own),
        ("again", "bool", .own), ("r", "u64", .ref)],
      syms := [(10, "i")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.init "y" (.leaf (lit (u 0)))] [2],
        nd [.init "i" (.leaf (lit (u 0)))] [3],
        nd [.init "more" (.leaf (lit (bool true)))] [4],
        nd [.init "again" (.leaf (lit (bool true)))] [5],
        nd [.formRef "r" (B "y")] [6],
        nd [.branch (B "more")] [7, 11],
        nd [.formRef "r" (at_ "x" [.index "Array<u64>" 10])] [8],
        nd [.assign (B "i") (.leaf (lit (u 1))), .scopeExit []] [9],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .scopeExit []] [10],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 6),
        nd [.scopeExit [["x", "y", "i", "more", "again", "r"]]] [12],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 10 (B "x"))] }

#guard premisesHold recaptured
#guard realizedThroughout (checkRun recaptured)
#guard trailAt recaptured (0, 7) == [(0, true), (0, true)]
#guard (checkRun recaptured).findings.isEmpty && (checkRun recaptured).exit == some 0
#eval expectEq "the symbols recaptured's references valid at head 6 name" (heldSymsAt recaptured (0, 6))
  [.header 6 "r" (.binding "x") [.index] 0]
#eval expectEq "recaptured's moved symbols" ((checkRun recaptured).of "CapturesKept") []

/-! ## The valuation at a machine that owes a step

Every statement that concludes agreement at a machine that owes a step.
`r = &x[i]` captures `i` as 0, and the next node sets `i` to 1 and owes a
release. At the machine that owes it the frame agrees under the run's
valuation and does not under one that gives the symbol `i`'s value there. No
premise of a statement reads the valuation at such a machine: `RealizesProgram`
and `ProvesHolds` read it at a running frame, whose strand owes nothing. Block
D's `CapturesKept` (#817) is the correction: it reads the first frame of a
strand that owes a step too, and `r`, valid on entry to node 4, names the
symbol, so the step into the machine that owes the release keeps it under the
run's valuation and does not under the one that moves it there
(`owedMoved`). -/

/-- `r = &x[i]` with `i` 0, then `i = 1`. -/
def capturedThenOwed : Lowered :=
  { prog := [{
      locals := [("x", "Array<u64>", .own), ("i", "u64", .own), ("r", "u64", .ref)],
      syms := [(10, "i")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.init "i" (.leaf (lit (u 0)))] [2],
        nd [.formRef "r" (at_ "x" [.index "Array<u64>" 10])] [3],
        nd [.assign (B "i") (.leaf (lit (u 1))), .scopeExit []] [4],
        nd [.scopeExit [["x", "i", "r"]]] [5],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 10 (B "x"))] }

/-- Whether the root frame agrees at the first machine of the run at point
`pt` that owes a step: under the run's valuation, and under that valuation
with symbol `s` given the value `v`. -/
def owedUnder (L : Lowered) (pt : Pt) (s : Sym) (v : Nat) : Option (Bool × Bool) :=
  let ms := (machinesFrom L 400 (Machine.start L) []).filter fun (m, _) =>
    match rootFrame m with
    | some (st, f) => f.point == pt && !st.pending.isEmpty
    | none => false
  ms.head?.map fun (m, vals) =>
    (rootAgrees L m (valOf vals), rootAgrees L m fun act x => if x == s then v else valOf vals act x)

#guard premisesHold capturedThenOwed
#guard realizedThroughout (checkRun capturedThenOwed)
#guard ((checkRun capturedThenOwed).of "FrameAgrees").isEmpty
#guard owedUnder capturedThenOwed (0, 4) 10 1 == some (true, false)

/-- The captured symbols the step into the first machine of the run at point
`pt` that owes a step moves (`capturesMoved`): under the run's valuation, and
under that valuation with symbol `s` given the value `v` at that machine. -/
def owedMoved (L : Lowered) (pt : Pt) (s : Sym) (v : Nat) : Option (List Finding × List Finding) :=
  let ms := machinesFrom L 400 (Machine.start L) []
  let owing := (ms.zip ms.tail).find? fun (_, (m', _)) =>
    match rootFrame m' with
    | some (st, f) => f.point == pt && !st.pending.isEmpty
    | none => false
  owing.bind fun ((m, before), (m', now)) =>
    (rootFrame m').map fun (_, f) =>
      let acts := m.strands.flatMap fun st => st.frames.map (·.act)
      (capturesMoved L m' before now acts,
        capturesMoved L m' before (((f.act, s), v) :: now.filter (·.1 != (f.act, s))) acts)

#guard ((checkRun capturedThenOwed).of "CapturesKept").isEmpty
#eval expectEq "the symbols capturedThenOwed's references valid at node 4 name" (heldSymsAt capturedThenOwed (0, 4))
  [10]
#eval expectEq "capturedThenOwed's moved symbols at the owed release, as run and with the symbol 10 given 1"
  (owedMoved capturedThenOwed (0, 4) 10 1) (some ([], [("CapturesKept", "function 0 node 4: symbol 10")]))

/-! ## An alias of a loop-carried indexed reference, after its index is read again

REF-1's opaque identity of a rebound index. `r` carries `&x[i].0` around the
loop, so the head's summary names the path `x[ι].0`, with the head's identity
`ι` in place of the formation's symbol `s` [REF-1]. In the body `q = &r^`
takes that path, the formation `r = &x[i].0` reads `s` again, and a write of
`x[j]` follows, with `i != j` true and proved there. The fact names `s` and
not `ι`, so the write is not judged apart from `q`'s `x[ι].0`: it ends `q`
[REF-2], and the read through `q` after it is refused. In the second
iteration `q` holds the element the first selected, which the write replaces.
Before the head had the identities its summary named `s`, the write was
judged apart from `q`'s `x[s].0`, the program was accepted, and the run's
frame did not agree from the write's node on, with the premise that a
captured symbol keeps its value false of the run at the formation's second
step. With the read before the write (`staleAliasReadFirst`) the program is
accepted and its run is clean. -/

/-- Symbol 0 is read from `i` and symbol 1 from `j`; the loop runs twice, with
`i`, `j` as 0, 2 and then 1, 0. -/
def staleAlias : Lowered :=
  { prog := [{
      locals := [("x", "Slots<Box<u64>>", .own), ("y", "Box<u64>", .own), ("i", "u64", .own), ("j", "u64", .own),
        ("more", "bool", .own), ("again", "bool", .own), ("r", "u64", .ref), ("q", "u64", .ref)],
      syms := [(0, "i"), (1, "j")],
      nodes := [
        nd [.init "x" (.leaf (lit (full [boxed (u 1), boxed (u 2), boxed (u 3)])))] [1],
        nd [.init "y" (.leaf (lit (boxed (u 0))))] [2],
        nd [.init "i" (.leaf (lit (u 0)))] [3],
        nd [.init "j" (.leaf (lit (u 2)))] [4],
        nd [.init "more" (.leaf (lit (bool true)))] [5],
        nd [.init "again" (.leaf (lit (bool true)))] [6],
        nd [.formRef "r" (at_ "y" [.field 0])] [7],
        nd [.branch (B "more")] [8, 16],
        nd [.formRef "q" (via "r")] [9],
        nd [.formRef "r" (at_ "x" [.index "Slots<Box<u64>>" 0, .field 0])] [10],
        nd [.assign (at_ "x" [.index "Slots<Box<u64>>" 1]) (.leaf (lit (boxed (u 9)))), .scopeExit []] [11],
        nd [.read (via "q")] [12],
        nd [.assign (B "i") (.leaf (lit (u 1))), .scopeExit []] [13],
        nd [.assign (B "j") (.leaf (lit (u 0))), .scopeExit []] [14],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .scopeExit []] [15],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit [["q"]]] [] (some 7),
        nd [.scopeExit [["x", "y", "i", "j", "more", "again", "r"]]] [17],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 0 (B "x")), (0, .ltLen 1 (B "x")), (0, .ne 0 1)] }

/-- Whether every fact of a lowering holds, under the run's valuation, at
each machine of its run whose root frame is about to step at a node `ask`
names. -/
def factsHoldAt (L : Lowered) (ask : Nat → Bool) : Bool :=
  (machinesFrom L 400 (Machine.start L) []).all fun (m, vals) =>
    match rootFrame m with
    | some (st, f) =>
      !(st.pending.isEmpty && ask f.point.2) || answersHold L f (valOf vals f.act) m.store
    | none => true

#eval expectEq "staleAlias's rejections" (rejectionsOf staleAlias) ["REF-2 at node 11"]
#guard factsHoldAt staleAlias fun j => decide (7 ≤ j) && decide (j < 16)

/-- `staleAlias` with the read through `q` before the write of `x[j]`. -/
def staleAliasReadFirst : Lowered :=
  let b := staleAlias.prog.getD 0 {}
  let nodes := (b.nodes.set 10 (nd [.read (via "q")] [11])).set 11
    (nd [.assign (at_ "x" [.index "Slots<Box<u64>>" 1]) (.leaf (lit (boxed (u 9)))), .scopeExit []] [12])
  { staleAlias with prog := [{ b with nodes }] }

#eval expectEq "staleAliasReadFirst's rejections" (rejectionsOf staleAliasReadFirst) []
#guard premisesHold staleAliasReadFirst
#eval expectEq "staleAliasReadFirst's run" ((checkRun staleAliasReadFirst).findings, (checkRun staleAliasReadFirst).exit)
  ([], some 0)

/-! ## Instances of `FramesAgree` found before block F's proofs (#819)

Each run below met the premises of `RealizesProgram` that judged the program
before block F's corrections, every step it takes realizes its node, and a
frame of a machine it reaches did not agree (`frameAgrees`, and the clause
for waiting frames as first written, which read a waiting frame's arguments
in the store as it is now), so the invariant as then written did not hold of
it. `research/investigations/spec-redesign/LEAN-L4.md` records each with the
premise it showed missing. Where part 1 of block F corrected the statements,
the section checks the correction: a premise now false of the program, the
others holding (`missesOnly`), or a clause that now holds; where another
block's correction excludes the instance, the section checks that
(`vacantArg`). -/

/-- The declared type of a root of the strand's frames `frames` in store
`store` (`stackRootTy`). -/
def frameTypes (L : Lowered) (frames : List (Frame Pt)) (store : Store) : Root → Option T :=
  stackRootTy L.prog { node := fun p => some p } frames store

/-- At the first step at `pt`, whether the running frame agrees with the
analysis's state on entry to its node under the valuation `val` of its
activation, in the machine's store with `edit` applied to it, the roots'
types given by `ty` of the strand's frames. -/
def agreesWith (L : Lowered) (pt : Pt) (val : ActId → Valuation) (edit : ActId → Store → Store)
    (ty : List (Frame Pt) → Store → Root → Option T) (tc : TypeCells T := cells) : Bool :=
  match stepAt L pt, L.prog[pt.1]? with
  | some (m, f, _), some b =>
    match ((analyzeBody tc (L.pr pt.1) b).pass.ins[pt.2]?).bind id, m.strands.head? with
    | some a, some st =>
      frameAgrees tc (val f.act) (edit f.act m.store) m.trace (ty st.frames (edit f.act m.store)) b f.act [] [] a
    | _, _ => false
  | _, _ => false

/-- At the first step at `pt`, whether the running frame agrees with the
analysis's state on entry to its node, in the machine's store with `edit`
applied to it. -/
def agreesIn (L : Lowered) (pt : Pt) (edit : ActId → Store → Store) : Bool :=
  agreesWith L pt (valOf []) edit (frameTypes L)

/-! ### A local named as a parameter's entry binding

`f(p)` declares a reference variable named `entryName "p"`, the binding a
call gives `p`'s entry target, and binds it to its own local, so a frame does
not agree. `RealizesProgram` now takes a program in which no body declares or
names a name the machine gives a binding (`namesFormed`) [FORM-3], which this
one does; it meets every other premise. -/

/-- `f(&x)`, whose body binds its local reference variable `$inp` to its
local `loc`. -/
def shadowedEntry : Lowered :=
  { prog := [{
      locals := [("x", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.call 1 [.ref (B "x")] [] none false] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref)],
      locals := [("loc", "Pair", .own), (entryName "p", "Pair", .ref)],
      row := [rowReads "p"],
      nodes := [
        nd [.init "loc" (.agg false 0 [lit (u 5), lit (u 6)])] [1],
        nd [.formRef (entryName "p") (B "loc")] [2],
        nd [retUnit] []] }] }

#guard missesOnly shadowedEntry ["namesFormed"]
#guard realizedThroughout (checkRun shadowedEntry)
#guard !((checkRun shadowedEntry).of "FrameAgrees").isEmpty

/-! ### A descriptor word named as a place

`f(&w.len)` passes a reference to the `len` word of a window of two, and `f`
writes 1 through it: `main`'s `w` then has two full slots and `len` 1. The
row says so. In `headWrite`, one
frame forms `r = &w[0]` on a full ring and assigns its `head` word, and in
`headSwap` exchanges it with a local: the ring still has [WIN-1]'s shape, and
`r`'s location `w[0]` selects another slot than `r` holds. In
`summarizedMeasure` the write goes through a reference variable a loop's head
summarizes. The analysis judges each a write of a word, or an argument at a
parameter its callee writes, and rejects it [TYPE-2] (`writesMeasure`): the
rejection is the only one, and each keeps the form and the consumed
arguments' apartness. Realization also checks the actual descriptor address
at formation and at each ordinary write. -/

/-- Whether the analysis rejects program `L` by TYPE-2 at `nodes`
alone, where the program keeps the other two premises of the judgment. -/
def writesWordAt (L : Lowered) (nodes : List Nat) : Bool :=
  rejectionsOf L == nodes.map (fun n => s!"TYPE-2 at node {n}") &&
    programFormed cells L.pr L.prog && programArgsApart cells L.pr L.prog

/-- `f(&w.len)` on a window of two; `f` assigns 1 through its parameter. -/
def lenRef : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.ref (at_ "w" [.measure Layout.len])] [at_ "w" [.measure Layout.len]] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p") (.leaf (lit (u 1))), .scopeExit []] [1],
        nd [retUnit] []] }] }

#guard writesWordAt lenRef [1]
#eval expectEq "lenRef's argument and the write through the parameter"
  ((checkRun lenRef).of "realizes", leavesAt lenRef (1, 0))
  (["function 1 node 0"], some true)
/- `f`'s row writes through its parameter, so its frame must hold a part of the
parameter's type there (`argTyped`): with the target at `w`'s `len` word it
does not agree on entry, before its write. -/
#eval expectEq "lenRef's frames that do not agree" (((checkRun lenRef).of "FrameAgrees").take 1)
  ["function 1 node 0"]

/-- `f(&w.len)` on a window of two, where `f` only reads its parameter's
target. The callee's row does not write through the parameter, so it may
select a word (`argTyped`), and the program is covered. -/
def lenRead : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.ref (at_ "w" [.measure Layout.len])] [] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowReads "p"],
      nodes := [
        nd [.read (via "p"), .scopeExit []] [1],
        nd [retUnit] []] }] }

/-- Whether the statements speak of program `L` and hold of its run: it meets
every program premise, every step realizes its node, every frame agrees at
every machine and the run ends with status 0 and no finding. -/
def coveredRun (L : Lowered) : Bool :=
  let r := checkRun L
  premisesHold L && r.exit == some 0 && r.findings.isEmpty

#guard coveredRun lenRead

/-- `r = &w[0]` on a full ring of two, then `w.head = 1`. -/
def headWrite : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 2 0 [some (u 1), some (u 2)])))] [1],
        nd [.formRef "r" (at_ "w" [.index "Ring<u64>" 0])] [2],
        nd [.assign (at_ "w" [.measure Layout.head]) (.leaf (lit (u 1))), .scopeExit []] [3],
        nd [.scopeExit [["w", "r"]]] [4],
        nd [retStatus 0] []] }] }

#guard writesWordAt headWrite [2]
#eval expectEq "headWrite's descriptor edit" ((checkRun headWrite).of "realizes", leavesAt headWrite (0, 2))
  (["function 0 node 2"], some true)
#eval expectEq "headWrite's frames that do not agree" (((checkRun headWrite).of "FrameAgrees").take 1)
  ["function 0 node 3"]

/-- `r = &w[0]` on a full ring of two, then `swap(w.head, x)` with `x` 1
[OP-11]. The exchange changes the slot at offset zero. -/
def headSwap : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("x", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 2 0 [some (u 1), some (u 2)]))), .init "x" (.leaf (lit (u 1)))] [1],
        nd [.formRef "r" (at_ "w" [.index "Ring<u64>" 0])] [2],
        nd [.swap (at_ "w" [.measure Layout.head]) (B "x"), .scopeExit []] [3],
        nd [.scopeExit [["w", "x", "r"]]] [4],
        nd [retStatus 0] []] }] }

#guard writesWordAt headSwap [2]
#eval expectEq "headSwap's descriptor edit" ((checkRun headSwap).of "realizes", leavesAt headSwap (0, 2))
  (["function 0 node 2"], some true)
#eval expectEq "headSwap's frames that do not agree" (((checkRun headSwap).of "FrameAgrees").take 1)
  ["function 0 node 3"]

/- The same exchange and the same machine code as headSwap, with a field
step at the position of the head word in place of the measure step.
The ring declares no such field [TYPE-2]. -/
def headAsField : Lowered :=
  let b := headSwap.prog.getD 0 {}
  let node := nd [.swap (at_ "w" [.field Layout.head]) (B "x"), .scopeExit []] [3]
  { headSwap with prog := [{ b with nodes := b.nodes.set 2 node }] }

/-- Check the captured target against the same location on both sides of
the exchange. Report the static verdict separately from the trace. -/
def headSelection (L : Lowered) : Option (Bool × Bool × Bool) := do
  let (m, f, .ok s es _) ← stepAt L (0, 2) | none
  let (st, _) ← rootFrame m
  let r := Root.binding f.act "r"
  let some (.ref q _) := m.store.root? r | none
  let some (.ref q' _) := s.root? r | none
  let b ← L.prog[0]?
  let some out ← (analyzeBody cells (L.pr 0) b).pass.outs[2]? | none
  let h ← out.holders.find? (·.name == "r")
  let [l] := h.targets | none
  guard (q == q' && s.placeExists q && refValid (m.afterRow st.id s es).trace r)
  let selects := fun store => locHolds cells (valOf [] f.act) store f.act l [q] none
  return (h.invalid.isNone, selects m.store, selects s)

-- A field step can be above a slot at machine depth two. Unlike a
-- measure, it has no WIN-2 separation from the index. The trace and
-- the changed selection remain the same in the two executions.
#guard headSelection headSwap == some (true, true, false)
#guard headSelection headAsField == some (false, true, false)
#guard agreesIn headAsField (0, 2) (fun _ s => s)
#eval expectEq "headAsField's undeclared field" ((checkRun headAsField).of "realizes", leavesAt headAsField (0, 2))
  (["function 0 node 2"], some true)
#guard ((checkRun headAsField).of "CapturesKept").isEmpty

/- The ring declares no field, so a field step at it is of no layout its type
has [TYPE-2]: the program's premises refuse the exchange (`layoutTyped`), as
the judgment refuses `headSwap`'s write of the word. -/
#eval expectEq "a field step at a ring's head word against the program premises"
  (premisesHold headAsField, premisesMissed headAsField) (false, ["callsTyped"])

/-- `s = &w[0]` on a full ring of two, then `r = &w.len` and a loop that
binds `r = &w.head`, so that the loop head's description of `r` is a cover
anchored at `w`, then `r^ = 1` after the loop: the write sets `w.head` to 1.
`s`'s location `w[0]` then selects another slot than `s` holds. The cover
does not give the tail the write reaches, and keeps that a location it stands
for crossed a measure, as a summarized description keeps each readonly
restriction crossed at formation [REF-1]; by it the write is rejected. -/
def summarizedMeasure : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("more", "bool", .own), ("s", "u64", .ref), ("r", "u64", .ref)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 2 2 0 [some (u 1), some (u 2)])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "s" (at_ "w" [.index "Ring<u64>" 0])] [3],
        nd [.formRef "r" (at_ "w" [.measure Layout.len])] [4],
        nd [.branch (B "more")] [5, 7],
        nd [.formRef "r" (at_ "w" [.measure Layout.head])] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 4),
        nd [.assign (via "r") (.leaf (lit (u 1))), .scopeExit []] [8],
        nd [.scopeExit [["w", "more", "s", "r"]]] [9],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 0 (B "w"))] }

#guard writesWordAt summarizedMeasure [7]
#eval expectEq "summarizedMeasure's two descriptor bindings and the write through the cover"
  ((checkRun summarizedMeasure).of "realizes", leavesAt summarizedMeasure (0, 7))
  (["function 0 node 7"], some true)
/- `r` holds a reference to a word of `w` from node 3 on, which its locations
mark (`Loc.mayWord`), so the frame agrees until the write the loop's cover
hides: that write changes the slot `s`'s location names. -/
#eval expectEq "summarizedMeasure's frames that do not agree"
  (((checkRun summarizedMeasure).of "FrameAgrees").take 1) ["function 0 node 8"]

/-! ### A write through a loop-carried element reference (#923)

Both formations of r name elements, of the two rings `w` holds, so they
reach the loop head with two static shapes under one root and the head
describes r by a cover anchored at w [REF-1]. The loop leaves r at slot 1 of
the second ring, where s names slot 0. The changed code reads the same
reference and old element, then writes the new word at that ring's head
instead of that element. The second assignment can restore the head before
the row ends. -/

/-- The second ring of `w`, where `s` and the loop's formation of `r` are. -/
def secondRing (act : ActId) : Place := (Place.binding act "w").below [1]

def redirectElement : Row Pt → Row Pt
  | .read p k => .read p fun h => redirectElement (k h)
  | .write p v next =>
    let q := if p == (secondRing oneAct).below [Layout.slots, 1] then
      (secondRing oneAct).below [Layout.head] else p
    .write q v (redirectElement next)
  | row => row

/-- Slot `i` of ring `k` of `w`. -/
def ringOf (k : Nat) (i : Sym) : RPlace T := at_ "w" [.field k, .index "Ring<u64>" i]

/-- `s = &w.1[0]`, `r = &w.0[0]`, then a loop that binds `r = &w.1[1]`, then
`r^ = 1`, and with `restore` `r^ = 0`, after the loop. -/
def coveredElement (redirect restore : Bool) : Lowered :=
  let assignments : List (Ev T) := [.assign (via "r") (.leaf (lit (u 1)))] ++
    (if restore then [.assign (via "r") (.leaf (lit (u 0)))] else [])
  { prog := [{
      locals := [("w", "RingPair", .own), ("more", "bool", .own), ("s", "u64", .ref), ("r", "u64", .ref)],
      nodes := [
        nd [.init "w" (.leaf (lit (strct [storage 2 2 0 [some (u 3), some (u 4)],
          storage 2 2 0 [some (u 1), some (u 2)]])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "s" (ringOf 1 0)] [3],
        nd [.formRef "r" (ringOf 0 0)] [4],
        nd [.branch (B "more")] [5, 7],
        nd [.formRef "r" (ringOf 1 1)] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 4),
        nd (assignments ++ [.scopeExit []]) [8],
        nd [.scopeExit [["w", "more", "s", "r"]]] [9],
        nd [retStatus 0] []] }],
    patch := if redirect then [((0, 7), redirectElement)] else [] }

/-- Check the actual instruction prefix, including the displacement
temporary, and the final store against the very same holder and slot. -/
def coveredSelection (L : Lowered) : Option (Bool × Bool × Bool) := do
  let pt := (0, 7)
  let (m, f, .ok finalStore es _) ← stepAt L pt | none
  let (st, _) ← rootFrame m
  let .ok mid prefixEvents _ := execRow st.reach (Row.beforeAccess pt 4 (L.rowAt pt f.act)) m.store [] | none
  let b ← L.prog[0]?
  let some out ← (analyzeBody cells (L.pr 0) b).pass.outs[7]? | none
  let h ← out.holders.find? (·.name == "s")
  let [l] := h.targets | none
  let root := Root.binding f.act "s"
  let w := secondRing f.act
  let q := w.below [Layout.slots, 0]
  guard (h.invalid.isNone && heldTargets m.store (.binding f.act "r") == [w.below [Layout.slots, 1]])
  guard (heldTargets m.store root == [q] && heldTargets mid root == [q] && heldTargets finalStore root == [q])
  guard (mid.placeExists q && refValid (m.afterRow st.id mid prefixEvents).trace root &&
    finalStore.placeExists q && refValid (m.afterRow st.id finalStore es).trace root)
  let selected := fun store => locHolds cells Sym.own store f.act l [q] none
  return (selected m.store, selected mid, selected finalStore)

#guard coveredAt (coveredElement false false) 0 7 "r"
#guard premisesHold (coveredElement false false) && realizedThroughout (checkRun (coveredElement false false))
#guard coveredSelection (coveredElement false false) == some (true, true, true)
#guard ((checkRun (coveredElement false false)).of "RowEventsAgree").isEmpty
#guard coveredSelection (coveredElement true false) == some (true, false, false)
#guard coveredSelection (coveredElement true true) == some (true, false, true)
#guard ((checkRun (coveredElement true true)).of "RowEventsAgree").isEmpty
#guard [false, true].all fun restore =>
  let L := coveredElement true restore
  premisesHold L && agreesIn L (0, 7) (fun _ s => s) && ((checkRun L).of "CapturesKept").isEmpty

/- The redirected write is at a place the cover of `r` selects, the ring's
head word, and not at the slot the reference `r` holds when it is made: the
step realizes no node (`accessHeld`) [REF-1], with the head restored after it
or not. The harness reports `RowEventsAgree` of a step whether or not it
realizes its node (`frameChecks`), so the run that leaves `s` selecting
another slot keeps that finding, of a step no statement speaks of; and the
selection lost between the two writes is that of code the step's realization
now refuses. -/
#eval expectEq "the redirected writes through a covered element reference"
  ([false, true].map fun restore => firstUnrealized (coveredElement true restore))
  [some "function 0 node 7", some "function 0 node 7"]

/-- The findings of the statements on a row's accesses at the redirected
write of `coveredElement true false`, judged by the definitions the statements
read (`rowFindings`) with REF-2's tests alone as the test of what an access
keeps (`keepsTests`, `RowAccess.Keeps` before item 923), or with
`keepsAccess`. -/
def redirectedFindings (wordsToo : Bool) : Option (List Finding) := do
  let L := coveredElement true false
  let (m, f, _) ← stepAt L (0, 7)
  let (st, _) ← rootFrame m
  let test : Option KeepsTest :=
    if wordsToo then none else some fun _ _ a w => keepsTests st.id (m.originOf st.id) a w
  return rowFindings cells L [] m st f test

/- REF-2's tests keep `s` across the write of the head word, after which its
location selects another slot: `RowSelectionKept` as first stated was false
there. The write is at a descriptor word `s`'s selection is read at, so
`keepsAccess` does not keep it: the clause part 5 proves refuses the access,
and part 6 does not speak of it. The cover `r` selects a slot of the same
ring, so the head word is one that counts `r`'s slot filled, and `keepsAccess`
keeps `r` neither (`slotWordsKept`). The walk also judges `RowBoundarySelected`
at the row's event boundaries, whichever test it reads the accesses by, and
reports it for `s` at this step, which realizes no node. -/
#eval expectEq "the statements on the redirected write, with REF-2's tests alone and with keepsAccess"
  (redirectedFindings false, redirectedFindings true)
  (some [("RowSelectionKept", "function 0 node 7: s"), ("RowBoundarySelected", "function 0 node 7: s")],
    some [("RowInvalidationSound", "function 0 node 7: s"), ("RowInvalidationSound", "function 0 node 7: r"),
      ("RowBoundarySelected", "function 0 node 7: s")])

/-! ### A reference to a slot past `len`

`f(&w[1])` on a window of length 1 and capacity 2 passes a reference to a
vacant slot for a parameter `f`'s row reaches. Chapter 7's judgments ask no
bound of a subscript, which [OP-4] owes. `f`'s frame does not agree at its
entry; its first step reads the slot and is not defined, and a step that is
not defined realizes its node. Every step realized its node. A reference a
location holds is now selected with each subscript below its base's `len`
(`locHolds`, `Loc.boundedAt`, block D's correction, #817), which the call's
arguments are read by (`callArgsMatch`), so the call's step is the first not
to realize its node; block D's `pastLen` shows the same bound at a
formation. -/

/-- `f(&w[1])` with `w` of length 1 and capacity 2; `f` reads its parameter. -/
def vacantArg : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 1 2 0 [some (u 1), none])))] [1],
        nd [.call 1 [.ref (at_ "w" [.index "Slots<u64>" 1])] [] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowReads "p"],
      nodes := [
        nd [.read (via "p")] [1],
        nd [retUnit] []] }] }

#guard premisesHold vacantArg
#eval expectEq "vacantArg's first unrealized step" (firstUnrealized vacantArg) (some "function 0 node 1: what it leaves")
#guard (checkRun vacantArg).stuck vacantArg
#eval expectEq "vacantArg's frames that do not agree" ((checkRun vacantArg).of "FrameAgrees")
  ["function 1 node 0"]

/-! ### A parameter the row does not reach, below one it writes

`f(&e, &e.0[1])` with `e` holding its first variant, a window; `f`'s row
writes `p^` and has no entry for `r`. `f` assigns `e`'s other variant, a word,
through `p^`, and then the first again. Between the two, the target `r` was
passed lies under no place an argument of the call selects at `r`'s type:
`e.0[1]` selects nothing, `e.0` holding no window, and the part of `e` at that
path has no type. The clause for waiting frames as first written spoke of
every reference parameter's target, and `fitsIn` of those the row reaches.
The clause now reads the places selected by write entries (`waitsHeld`). What
`f` may write is `main`'s `e`, a binding of `main` it holds live, and no frame
of the run fails to agree. The fixtures' derivation proves `e`'s variant at
every node of `main`; the instance's proves it at the call's node only, where
it holds and where the formation reads it. -/

/-- `Either`'s first variant, holding a window of two. -/
def eitherWindow : Owned := .agg false 0 (Parts.ofList [some (full [.int 8 false 1, .int 8 false 2])])

/-- `Either`'s second variant, holding a word. -/
def eitherWord : Owned := .agg false 1 (Parts.ofList [some (u 7)])

/-! ### The type and shape owed at the last read (#923)

The first arm of Either binds a window. The other arm has a word at
the same offset. The last read changes no part of the store. -/

def armThenRead (value : Owned) : Lowered :=
  { prog := [{
      locals := [("e", "Either", .own), ("p", "Either", .ref), ("r", "Slots<u8>", .ref)],
      nodes := [
        nd [.init "e" (.leaf (lit value))] [1],
        nd [.formRef "p" (B "e")] [2],
        nd [.selectRef (via "p") 0 [("r", 0)], .read (B "e")] [3],
        nd [.scopeExit [["e", "p", "r"]]] [4],
        nd [retStatus 0] []] }],
    patch := [((0, 2), fun _ =>
      let e := Place.binding oneAct "e"
      .read (Place.binding oneAct "p") fun _ =>
        .write (Place.binding oneAct "r") (.ref (e.below [0]))
          (.read e fun _ => .finish (.goto (0, 3))))] }

def armSelection (L : Lowered) : Option (Bool × Bool) := do
  let pt := (0, 2)
  let (m, f, .ok s es _) ← stepAt L pt | none
  let (st, _) ← rootFrame m
  let .ok mid prior _ := execRow st.reach (Row.beforeAccess pt 2 (L.rowAt pt f.act)) m.store [] | none
  let b ← L.prog[0]?
  let some out ← (analyzeBody cells (L.pr 0) b).pass.outs[2]? | none
  let h ← out.holders.find? (·.name == "r")
  let [l] := h.targets | none
  let r := Root.binding f.act "r"
  let some (.ref q _) := mid.root? r | none
  guard (h.invalid.isNone && heldTargets s r == [q] && mid.placeExists q &&
    locHolds cells Sym.own mid f.act l [q] none && refValid (m.afterRow st.id mid prior).trace r)
  guard (fitsIn cells s b f.act [] out && refValid (m.afterRow st.id s es).trace r)
  return (heldFits cells s [] b "r" (.ref q), holderTyped cells s (frameTypes L st.frames s) b f.act h)

#guard premisesHold (armThenRead eitherWindow) && realizedThroughout (checkRun (armThenRead eitherWindow))
#guard armSelection (armThenRead eitherWindow) == some (true, true)
#guard ((checkRun (armThenRead eitherWindow)).of "RowEventsAgree").isEmpty
#guard premisesHold (armThenRead eitherWord) && agreesIn (armThenRead eitherWord) (0, 2) (fun _ s => s)
#guard (checkRun (armThenRead eitherWord)).of "realizes" == ["function 0 node 2: what it forms"]
#guard armSelection (armThenRead eitherWord) == some (false, false)

/-- `f(&e, &e.0[1])`; `f` assigns the second variant through `p^`, then the
first. -/
def unreachedBelow : Lowered :=
  { prog := [{
      locals := [("e", "Either", .own)],
      nodes := [
        nd [.init "e" (.leaf (lit eitherWindow))] [1],
        nd [.call 1 [.ref (B "e"), .ref (at_ "e" [.payload 0 0, .index "Slots<u8>" 1])] [B "e"] none false] [2],
        nd [.scopeExit [["e"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Either", .ref), ("r", "u8", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p") (.leaf (lit eitherWord)), .scopeExit []] [1],
        nd [.assign (via "p") (.leaf (lit eitherWindow)), .scopeExit []] [2],
        nd [retUnit] []] }],
    facts := [(0, .variant (B "e") 0)] }

#guard premisesHold unreachedBelow
#guard realizedThroughout (checkRun unreachedBelow)
#eval expectEq "unreachedBelow's frames that do not agree" ((checkRun unreachedBelow).of "FrameAgrees")
  ([] : List String)

/-! ## Block D's part 4 on main's realization (#921)

Part 4's research found six instances against its statements and block F's
`CallEntryAgrees` while realization judged a node's formations in the store
on entry to the node. Main now judges each formation, reference argument and
typed route in the store just before its event (`rowStoreBefore`,
`formationStep`, `rowSources`). `armThenRead` above is the selection of the
wrong arm through a reference. The four programs here are the others that
form a reference: after an end take in one node, a binding (`bindAfterPop`)
and a reference argument (`callAfterPop`); a subscript below a loop head's
cover (`indexThroughCover`); and a formation at an entry target whose variant
the row changed (`directEntryTarget`). Each met the judged premises, and the
step whose event forms the reference does not realize its node. The two
after an end take no longer meet them: the take writes the length that the
row's entry fact describes, so the subscript is rejected [OP-4], in bounds or
not. With the subscript in bounds the other two realize every step. The two instances
after them, `structArm` and `writeAroundPrepare`, after whose rows a statement
of part 4 is false, each miss a premise: the typing of an owned selection, and
the node's form after a self-tail call or what a step leaves prepared for one.
The harness reports each of part 4's statements by name where it fails after
a row (`rowEstablishedFindings`, `rowFindings`). -/

/-- An end take of two elements, then `r = &s[i]` in the same node. -/
def bindAfterPop (i : Nat) : Lowered :=
  { prog := [{
      locals := [("s", "Slots<u64>", .own), ("y", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "s" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.pop (B "s") "y", .formRef "r" (at_ "s" [.index "Slots<u64>" i])] [2],
        nd [.scopeExit [["s", "y", "r"]]] [3],
        nd [retStatus 0] []] }] }

/-- An end take of two elements, then `f(&s[i])` in the same node. -/
def callAfterPop (i : Nat) : Lowered :=
  { prog := [{
      locals := [("s", "Slots<u64>", .own), ("y", "u64", .own)],
      nodes := [
        nd [.init "s" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.pop (B "s") "y", .call 1 [.ref (at_ "s" [.index "Slots<u64>" i])] [] none false] [2],
        nd [.scopeExit [["s", "y"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowReads "p"],
      nodes := [
        nd [.read (via "p")] [1],
        nd [retUnit] []] }] }

/-- A value of `E`'s first variant. -/
def pairOfE (a b : Nat) : Owned := .agg false 0 (Parts.ofList [some (u a), some (u b)])

/-- `cur = &top.0`, then a loop that forms `seen = &cur^[i]` and rebinds
`cur = &top.1`; the head describes `cur` by the cover `top.**`, and each
window holds one element. -/
def indexThroughCover (i : Nat) : Lowered :=
  { prog := [{
      locals := [("top", "Top", .own), ("more", "bool", .own), ("cur", "Slots<E>", .ref), ("seen", "E", .ref)],
      nodes := [
        nd [.init "top" (.leaf (lit (strct [full [pairOfE 1 2], full [pairOfE 3 4]])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "cur" (at_ "top" [.field 0])] [3],
        nd [.branch (B "more")] [4, 7],
        nd [.formRef "seen" (via "cur" [.index "Slots<E>" i])] [5],
        nd [.formRef "cur" (at_ "top" [.field 1])] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["top", "more", "cur", "seen"]]] [8],
        nd [retStatus 0] []] }] }

/-- `f(&e, &e.0[1])`; `f`'s row writes `p^` and has no entry for `r`; `f`
assigns `e`'s word variant through `p^`, then forms `s` at the target `r` was
passed, written as a root of its own (`SRoot.refParam`). The fixture lowering
resolves no place rooted at a parameter's target, so the patch gives the
formation's one access. -/
def directEntryTarget : Lowered :=
  { prog := [{
      locals := [("e", "Either", .own)],
      nodes := [
        nd [.init "e" (.leaf (lit eitherWindow))] [1],
        nd [.call 1 [.ref (B "e"), .ref (at_ "e" [.payload 0 0, .index "Slots<u8>" 1])] [B "e"] none false] [2],
        nd [.scopeExit [["e"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Either", .ref), ("r", "u8", .ref)], locals := [("s", "u8", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p") (.leaf (lit eitherWord)), .scopeExit []] [1],
        nd [.formRef "s" ⟨.refParam "r", []⟩] [2],
        nd [.scopeExit [["s"]]] [3],
        nd [retUnit] []] }],
    facts := [(0, .variant (B "e") 0)],
    patch := [((1, 1), fun _ =>
      .write (Place.binding ([], 1) "s") (.ref ((Place.binding oneAct "e").below [0, Layout.slots, 1]))
        (.finish (.goto (1, 2))))] }

#eval expectEq "part 4's instances on main: the judged premises and the first unrealized step"
  ([bindAfterPop 1, callAfterPop 1, indexThroughCover 3, directEntryTarget].map fun L =>
    (judgedPremisesHold L, firstUnrealized L))
  [(false, some "function 0 node 1: what it leaves"), (false, some "function 0 node 1: what it leaves"),
   (true, some "function 0 node 4: what it leaves"), (true, some "function 1 node 1: what it forms")]
#eval expectEq "the same programs with the subscript in bounds: the first unrealized step and the findings"
  ([bindAfterPop 0, callAfterPop 0, indexThroughCover 0].map fun L => (firstUnrealized L, (checkRun L).findings))
  [(some "function 0 node 1: what it leaves", [("realizes", "function 0 node 1: what it leaves")]),
   (none, []), (none, [])]
#eval expectEq "an end take writes the length its subscript is asked of, whatever the subscript"
  ([bindAfterPop 0, bindAfterPop 1, callAfterPop 0, callAfterPop 1, indexThroughCover 0].map rejectionsOf)
  [["OP-4 at node 1"], ["OP-4 at node 1"], ["OP-4 at node 1"], ["OP-4 at node 1"], []]

/-! ### Last bindings in one node

`RowLastBinding` asks the selection of a reference variable's last binding in
the store right after it. A binding, an end take and a rebinding of the same
variable (`rebindAroundPop`), and a formation through a variable the node
has just rebound (`formThroughRebound`). With the formation's place present
the formation through a rebound variable realizes every step with no finding;
without it the step does not realize its node. A formation after the end take
is rejected [OP-4]: the take wrote the length the entry fact describes. -/

/-- `r = &s[first]`, an end take, then `r = &s[second]`, in one node. -/
def rebindAroundPop (first second : Nat) : Lowered :=
  { prog := [{
      locals := [("s", "Slots<u64>", .own), ("y", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "s" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.formRef "r" (at_ "s" [.index "Slots<u64>" first]), .pop (B "s") "y",
          .formRef "r" (at_ "s" [.index "Slots<u64>" second])] [2],
        nd [.scopeExit [["s", "y", "r"]]] [3],
        nd [retStatus 0] []] }] }

/-- `r = &s[i]`, then an end take, in one node. -/
def bindThenPop (i : Nat) : Lowered :=
  { prog := [{
      locals := [("s", "Slots<u64>", .own), ("y", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "s" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.formRef "r" (at_ "s" [.index "Slots<u64>" i]), .pop (B "s") "y"] [2],
        nd [.scopeExit [["s", "y", "r"]]] [3],
        nd [retStatus 0] []] }] }

/-- `c = &top.0`; then, in one node, `c = &top.1` and `seen = &c^[i]`. -/
def formThroughRebound (i : Nat) : Lowered :=
  { prog := [{
      locals := [("top", "Top", .own), ("c", "Slots<E>", .ref), ("seen", "E", .ref)],
      nodes := [
        nd [.init "top" (.leaf (lit (strct [full [pairOfE 1 2], full [pairOfE 3 4]])))] [1],
        nd [.formRef "c" (at_ "top" [.field 0])] [2],
        nd [.formRef "c" (at_ "top" [.field 1]), .formRef "seen" (via "c" [.index "Slots<E>" i])] [3],
        nd [.scopeExit [["top", "c", "seen"]]] [4],
        nd [retStatus 0] []] }] }

/-- Whether a program meets the judged premises, its first unrealized step,
its findings on the rows' statements and the nodes after whose rows its frame
does not agree. -/
def bindingStatus (L : Lowered) : Bool × Option String × List Finding × List String :=
  let r := checkRun L
  (judgedPremisesHold L, (r.of "realizes").head?, r.rowStatements, r.of "RowEventsAgree")

#eval expectEq "last bindings in one node on main's realization"
  ([rebindAroundPop 1 0, rebindAroundPop 0 1, formThroughRebound 0, formThroughRebound 3].map bindingStatus)
  [(false, some "function 0 node 1: what it leaves", [], []),
   (false, some "function 0 node 1: what it leaves", [], []),
   (true, none, [], []), (true, some "function 0 node 2: what it leaves", [], ["function 0 node 2"])]

/-- Whether the analysis holds reference variable `x` valid after node `j` of
function 0. -/
def heldValidAfter (L : Lowered) (j : Nat) (x : String) : Option Bool := do
  let b ← L.prog[0]?
  let some o ← (analyzeBody cells (L.pr 0) b).pass.outs[j]? | none
  let h ← o.holders.find? (·.name == x)
  return h.invalid.isNone

/- A formation followed by an end take in one node: the analysis ends the
reference at the take, whichever slot it selects, so the state after the
node says nothing of it, and the runs have no finding. -/
#eval expectEq "a formation, then an end take: the premises, whether the analysis holds r valid, the findings"
  ([0, 1].map fun i => let L := bindThenPop i
    (premisesHold L, heldValidAfter L 1 "r", (checkRun L).findings))
  [(true, some false, []), (true, some false, [])]

/-! ### The owners after a selection that consumes a struct

`RowOwnersLive`. `structArm` above selects variant 0 of a struct, which has
none, and covers its field: the event's accesses write the covered box to a
temporary (`evAccesses`), and the node owes that temporary no release, since
the releases read the variant's fields (`evTempReleases`). After the row the
temporary holds a value whose release does work, and no other clause fails.
A selection of an owned operand now names a variant its type has, and a
destructuring a struct, each binder and covered index a field of it
(`evTyped`, `armFieldsTyped`) [OWN-13, TYPE-8]. The program is formed and
`callsTyped` refuses it. The harness still reports the statement after
the unchecked row. -/

/-- After the row at `pt`, against the analysis's state after its node: the
fit, the owners, the entries apart with the references well formed, the
entries' types, and the valid holders' types. -/
def rowClauses (L : Lowered) (pt : Pt) : Option (Bool × Bool × Bool × Bool × Bool) := do
  let (m, f, .ok s _ ctl) ← stepAt L pt | none
  let (st, _) ← rootFrame m
  let b ← L.prog[pt.1]?
  let some o ← (analyzeBody cells (L.pr pt.1) b).pass.outs[pt.2]? | none
  let holes := ctl.pendingDest
  let ty := frameTypes L st.frames s
  return (fitsIn cells s b f.act holes o, ownersLive s b f.act holes ctl.releasedPlaces o,
    rowsApartHeld s b f.act && heldWellFormed s f.act, entriesTyped cells s ty b f.act,
    o.holders.all fun h => h.invalid.isSome || holderTyped cells s ty b f.act h)

#eval expectEq "structArm's clauses after node 1's row" (rowClauses structArm (0, 1))
  (some (true, false, true, true, true))
#eval expectEq "structArm's rows after which the owners are not live" ((checkRun structArm).of "RowOwnersLive")
  ["function 0 node 1"]

/-- `armFieldsTyped` of a destructuring of `v: t` into the binders `bs`. -/
def destructureTyped (t : T) (bs : List (String × Nat)) : Bool :=
  armFieldsTyped cells { locals := [("v", t, .own), ("n", "u64", .own)] } (mv (B "v")) none bs []

-- A destructuring names a struct [OWN-13]. A box also has one owned part
-- and no variant, but its release frees its cell, which a destructuring that
-- binds the content leaves to no event; a handle's release ends it.
#eval expectEq "destructurings of a struct, a box, a handle and a primitive"
  [destructureTyped "Token" [("n", 0)], destructureTyped "Box<u64>" [("n", 0)],
   destructureTyped "Shared" [], destructureTyped "u64" []]
  [true, false, false, false]

/-- `b: Box<u64>` destructured into `x`. -/
def boxDestructure : Lowered :=
  { prog := [{
      locals := [("b", "Box<u64>", .own), ("x", "u64", .own)],
      nodes := [
        nd [.init "b" (.leaf (lit (boxed (u 1))))] [1],
        nd [.destructure (mv (B "b")) [("x", 0)] []] [2],
        nd [.scopeExit [["b", "x"]]] [3],
        nd [retStatus 0] []] }] }

#eval expectEq "boxDestructure's missed premises" (premisesMissed boxDestructure) ["callsTyped"]

/-! ### Field names a destructuring and an own-place arm may write

A destructuring's field names are judged as an arm's: each field it writes is
written once, and a final `..` covers every field it does not write; a
repeated field name, or a missing one with no `..`, is a hard error
[GRAM-8, OWN-13]. `holderSplit` destructures `h: Holder`, whose one field is
a box, into the binders `bs`, covering the fields `cov`, and `ebArm` selects
variant 0 of `e: EB`, which holds a box, in the same way, and `handleSplit`
destructures a box and a handle. The field lists pass `armFieldsTyped`
only when the binders are in declaration order and the covered fields
are their complement. The unchecked runs below distinguish a duplicated
box, which still meets the liveness test, from a lost or repeated handle,
which also fails `RowsKeepHandles`. -/

/-- `h: Holder` destructured into `bs`, covering `cov`. -/
def holderSplit (bs : List (String × Nat)) (cov : List Nat) : Lowered :=
  { prog := [{
      locals := ("h", "Holder", .own) :: bs.map fun (x, _) => (x, "Box<u64>", .own),
      nodes := [
        nd [.init "h" (.agg false 0 [lit (boxed (u 1))])] [1],
        nd [.destructure (mv (B "h")) bs cov, .scopeExit []] [2],
        nd [.scopeExit [bs.map (·.1) ++ ["h"]]] [3],
        nd [retStatus 0] []] }] }

/-- Variant 0 of `e: EB` selected into `bs`, covering `cov`. -/
def ebArm (bs : List (String × Nat)) (cov : List Nat) : Lowered :=
  { prog := [{
      locals := ("e", "EB", .own) :: bs.map fun (x, _) => (x, "Box<u64>", .own),
      nodes := [
        nd [.init "e" (.leaf (lit (.agg false 0 (Parts.ofList [some (boxed (u 1))]))))] [1],
        nd [.select (mv (B "e")) 0 bs cov, .scopeExit []] [2],
        nd [.scopeExit [bs.map (·.1) ++ ["e"]]] [3],
        nd [retStatus 0] []] }] }

#eval expectEq "a field bound or covered: the premises, the run's findings"
  ([holderSplit [("a", 0)] [], holderSplit [] [0], ebArm [("a", 0)] [], ebArm [] [0]].map fun L =>
    (premisesHold L, (checkRun L).findings))
  [(true, []), (true, []), (true, []), (true, [])]

/-- The field lists GRAM-8 refuses, each named, in a destructuring and an arm. -/
def refusedFieldLists : List (String × Lowered) :=
  [("destructuring binding the field twice", holderSplit [("a", 0), ("b", 0)] []),
   ("destructuring neither binding nor covering the field", holderSplit [] []),
   ("destructuring binding and covering the field", holderSplit [("a", 0)] [0]),
   ("arm binding the field twice", ebArm [("a", 0), ("b", 0)] []),
   ("arm neither binding nor covering the field", ebArm [] []),
   ("arm binding and covering the field", ebArm [("a", 0)] [0])]

-- Both live names receive the one box in the unchecked row. Liveness
-- alone cannot establish that the field was named only once [GRAM-8].
#eval expectEq "two binders for one box: both hold the box and ownersLive holds"
  ([holderSplit, ebArm].map fun split =>
    let L := split [("a", 0), ("b", 0)] []
    match stepAt L (0, 1), rowClauses L (0, 1) with
    | some (_, f, .ok s _ _), some (_, live, _, _, _) =>
      live && ["a", "b"].all fun x => s.root? (.binding f.act x) == some (.owned (boxed (u 1)))
    | _, _ => false)
  [true, true]

#eval expectEq "GRAM-8 field lists: judgment, missed premises and row realization"
  (refusedFieldLists.map fun (n, L) =>
    (n, judgedPremisesHold L, premisesMissed L, realizedThroughout (checkRun L)))
  (refusedFieldLists.map fun (n, _) => (n, true, ["callsTyped"], true))

-- Equal field types leave declaration order and repetition to GRAM-8.
#eval expectEq "field indices in a struct, an owned arm and a reference arm"
  ([[("a", 0), ("b", 1)], [("a", 1), ("b", 0)], [("a", 0), ("b", 0)]].map fun bs =>
    let own : Body T := { locals := [("p", "Pair", .own), ("e", "E", .own),
      ("a", "u64", .own), ("b", "u64", .own)] }
    let refs : Body T := { locals := [("r", "E", .ref), ("a", "u64", .ref), ("b", "u64", .ref)] }
    (evTyped cells [own] 0 own (.destructure (bare (B "p")) bs []),
     evTyped cells [own] 0 own (.select (mv (B "e")) 0 bs []),
     evTyped cells [refs] 0 refs (.selectRef (via "r") 0 bs)))
  [(true, true, true), (false, false, false), (false, false, false)]

/-- Select one of `E`'s arms through a local reference. -/
private def referenceArm (v : Nat) (bs : List (String × Nat)) : Lowered :=
  { prog := [{
      locals := [("e", "E", .own), ("r", "E", .ref)] ++ bs.map fun (x, _) => (x, "u64", .ref),
      nodes := [
        nd [.init "e" (.agg false 0 [lit (u 1), lit (u 2)]), .formRef "r" (B "e")] [1],
        nd [.selectRef (via "r") v bs] [2],
        nd [.scopeExit [["e", "r"] ++ bs.map Prod.fst]] [3],
        nd [retStatus 0] []] }] }

-- O5233: the variant lookup runs for each binder's payload step.
#eval expectEq "reference arm variant indices with and without binders"
  ([(0, []), (2, []), (0, [("x", 0)]), (2, [("x", 0)])].map fun (v, bs) =>
    let L := referenceArm v bs
    let b := L.prog.getD 0 {}
    (evTyped cells L.prog 0 b (.selectRef (via "r") v bs), callsTyped cells L.prog))
  [(true, true), (true, true), (true, true), (false, false)]

-- The ordinary fixture lowering has no row for this event.
#eval expectEq "ordinary lowering at an empty reference arm"
  (match stepAt (referenceArm 2 []) (0, 1) with
   | some (_, _, .stuck why) => some why
   | _ => none)
  (some "an event this lowering does not lower")

-- Supply the single reference read so the checks see a successful arm row.
private def emptyReferenceArmRun (v : Nat) : Option (Bool × Option Nat × List Finding) := do
  let L := referenceArm v []
  let L := { L with patch := [((0, 1), fun _ => .read (Place.binding oneAct "r") fun _ => .finish (.goto (0, 2)))] }
  let (_, f, .ok _ [.access a _] (.goto (0, 2))) ← stepAt L (0, 1) | none
  guard (a.kind == .read && a.place == Place.binding f.act "r")
  let r := checkRun L
  return (premisesHold L && entryHasNoParameter L.prog, r.exit, r.findings)

#eval expectEq "checked execution of binderless reference arms"
  ([0, 2].map emptyReferenceArmRun) (List.replicate 2 (some (true, some 0, [])))

-- The unchecked rows alone do not detect these malformed field lists.
#eval expectNone "unexpected findings in unchecked box field lists"
  (refusedFieldLists.filterMap fun (n, L) =>
    let r := checkRun L
    if !r.findings.isEmpty then some s!"{n}: findings {r.findings}" else none)

-- The second variant and the struct have three equal-typed fields. A
-- reference arm omits fields without taking ownership of them [OWN-13].
private def threeFields (bs : List (String × Nat)) (cov : List Nat) : Bool × Bool × Bool :=
  let fs := ["u64", "u64", "u64"]
  let tc : TypeCells T := { cells with
    fields := fun t => if t == "Triple" then fs else cells.fields t
    variants := fun t => if t == "Choice" then [[], fs] else cells.variants t }
  let own : Body T := { locals := [("p", "Triple", .own), ("e", "Choice", .own),
    ("a", "u64", .own), ("b", "u64", .own), ("c", "u64", .own)] }
  let refs : Body T := { locals := [("r", "Choice", .ref),
    ("a", "u64", .ref), ("b", "u64", .ref), ("c", "u64", .ref)] }
  (evTyped tc [own] 0 own (.destructure (mv (B "p")) bs cov),
   evTyped tc [own] 0 own (.select (mv (B "e")) 1 bs cov),
   evTyped tc [refs] 0 refs (.selectRef (via "r") 1 bs))

#eval expectEq "GRAM-8: omit the middle field, repeat a name, or exceed either bound"
  [threeFields [("a", 0), ("b", 2)] [1],
   threeFields [("a", 0), ("b", 1), ("a", 2)] [],
   threeFields [("a", 0), ("b", 2), ("c", 3)] [1],
   threeFields [("a", 0), ("b", 2)] [1, 3]]
  [(true, true, true), (false, false, false), (false, false, false), (false, false, true)]

-- The first two lists have the right total count but cover a bound
-- field in place of an omitted one. The last two cover every index.
#eval expectEq "GRAM-8: misplaced cover, late reversal and nonadjacent repetition"
  [threeFields [("a", 0), ("b", 2)] [2],
   threeFields [("a", 1)] [0, 1],
   threeFields [("a", 0), ("b", 2), ("c", 1)] [],
   threeFields [("a", 0), ("b", 2), ("c", 0)] [1]]
  [(false, false, true), (false, false, true), (false, false, false), (false, false, false)]

/-- `a`'s handle, put into `r: BoxHandle` beside a box, and `r` destructured
into `bs`, covering `cov`: field 0 is the box, field 1 the handle. -/
def handleSplit (bs : List (String × Nat)) (cov : List Nat) : Lowered :=
  { prog := [{
      locals := [("a", "Shared", .own), ("r", "BoxHandle", .own)] ++
        bs.map fun (x, i) => (x, if i == 0 then "Box<u64>" else "Shared", .own),
      nodes := [
        nd [.share "a" (.leaf (lit (u 0))) "u64"] [1],
        nd [.init "r" (.agg false 0 [lit (boxed (u 1)), mv (B "a")])] [2],
        nd [.destructure (mv (B "r")) bs cov, .scopeExit []] [3],
        nd [.scopeExit [["a", "r"] ++ bs.map (·.1)]] [4],
        nd [retStatus 0] []] }] }

/-- The destructurings of `handleSplit`, each named: the handle bound,
covered, bound twice, neither bound nor covered, or bound and covered. -/
def handleSplits : List (String × Lowered) :=
  [("bound", handleSplit [("x", 0), ("s", 1)] []), ("covered", handleSplit [("x", 0)] [1]),
   ("bound twice", handleSplit [("x", 0), ("s", 1), ("t", 1)] []),
   ("neither bound nor covered", handleSplit [("x", 0)] []),
   ("bound and covered", handleSplit [("x", 0), ("s", 1)] [1])]

-- A run that meets every premise and the release statement's step premises
-- (`stepPremisesHold`) ends the one object's handle once, is not stuck and
-- has no finding [STOR-3, OWN-13].
#eval expectNone "a destructured handle that meets every premise and is not ended once"
  (handleSplits.filterMap fun (n, L) =>
    let r := checkRun L
    if premisesHold L && stepPremisesHold L &&
        (r.handleEnds != [([], 0)] || r.stuck L || !r.findings.isEmpty) then
      some s!"{n}: handle ends {r.handleEnds}, stuck {r.stuck L}, findings {r.findings}"
    else none)

-- The legal lists exercise the run above. Each other list fails the
-- field check independently of the handle accounting in its row.
#guard (handleSplits.take 2).all fun (_, L) => premisesHold L && stepPremisesHold L
#eval expectEq "invalid handle field lists: missed premises and unchecked row findings"
  ((handleSplits.drop 2).map fun (_, L) =>
    (judgedPremisesHold L, premisesMissed L, (checkRun L).findings))
  (List.replicate 3 (true, ["callsTyped"], [("RowsKeepHandles", "function 0 node 2")]))

/-! ### A write after a self-tail call prepared its arguments

`RowEntriesTyped`. `TokenOrCell`'s two variants hold a `Token` and a `Cell`,
two types of one shape. `main` passes `f` its `e`, holding the `Token`
variant, and a reference to that payload; `f`'s row writes `p` and does not
reach `r`. `f`'s self-tail call prepares `r`'s argument temporary, then, in the
same node or in a node between the call and its transfer, assigns the `Cell`
variant through `p`. The temporary still selects the payload, now a `Cell`,
which fits `Token`'s shape (`temporariesFit`) and is not of its type
(`entriesTyped`). Neither graph has the construct table's form for a
self-tail call [FN-10], which the release statement takes whole
(`tailCallsTransfer`), and every accepted case has it. Two of its parts now
refuse the two graphs: the node's form lets only scope exits come after a
self-tail call (`tailCallEnds` in `nodeFormed`), and a step whose node makes
no self-tail call leaves no reference prepared for one (`stepLeaves`). The
harness, which does not read the form, still reports the statement after the
row of the call's node. -/

/-- `TokenOrCell`'s first variant. -/
def tokenIn : Owned := .agg false 0 (Parts.ofList [some (strct [u 1])])

/-- `TokenOrCell`'s second variant. -/
def cellIn : Owned := .agg false 1 (Parts.ofList [some (strct [u 2])])

/-- `main` calls `f(true, &e, &e.0)`; `f` makes a self-tail call with
`(false, p, r)` and assigns `p^ = cellIn`, after the call in its node or in a
node of its own before the transfer. -/
def writeAroundPrepare (between : Bool) : Lowered :=
  let call : Ev T := .call 1 [.own (lit (bool false)), .ref (via "p"), .ref (via "r")] [via "p"] none true
  let write : Ev T := .assign (via "p") (.leaf (lit cellIn))
  let exit : Ev T := .scopeExit [["more", "p", "r"]]
  { prog := [{
      locals := [("e", "TokenOrCell", .own)],
      nodes := [
        nd [.init "e" (.leaf (lit tokenIn))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (B "e"), .ref (at_ "e" [.payload 0 0])] [B "e"] none false] [2],
        nd [.scopeExit [["e"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "TokenOrCell", .ref), ("r", "Token", .ref)],
      row := [rowWrites "p"],
      nodes := if between then [
        nd [.branch (B "more")] [1, 4],
        nd [call] [2],
        nd [write, exit] [3],
        nd [.transfer 1 3] [],
        nd [exit] [5],
        nd [retUnit] []]
      else [
        nd [.branch (B "more")] [1, 3],
        nd [call, write, exit] [2],
        nd [.transfer 1 3] [],
        nd [exit] [4],
        nd [retUnit] []] }],
    facts := [(0, .variant (B "e") 0)] }

#eval expectEq "a write after a self-tail call's preparation: premises, nodes not formed, first unrealized step, clauses after its row, form"
  ([(false, (1, 1)), (true, (1, 2))].map fun (between, pt) =>
    let L := writeAroundPrepare between
    (judgedPremisesHold L, unformedNodes L, firstUnrealized L, rowClauses L pt, tailCallsTransfer L.prog))
  [(false, [(1, 1)], none, some (true, true, true, false, true), false),
   (true, [], some "function 1 node 2: what it leaves", some (true, true, true, false, true), false)]
#eval expectEq "the write in the call's node: the rows after which the entries are not typed"
  ((checkRun (writeAroundPrepare false)).of "RowEntriesTyped") ["function 1 node 1"]
#eval expectEq "the accepted cases whose self-tail calls do not lead to their transfers"
  ((cases.filter (·.modelRule.isNone)).filterMap fun c =>
    if tailCallsTransfer c.low.prog then none else some (c.id.getD "probe"))
  ([] : List String)

/-! ### The holders on entry

`RowEntryHolder`. A holder the analysis holds valid after the node and that no
record of the row binds is a holder on entry with the same description. At
`bindAfterPop 0`'s node 1, which binds `r`, the check holds of the analysis's
state after the node, and fails once a holder the row does not bind is added
to it. -/

/-- The check of `RowEntryHolder` (`entryHoldersKept`) at `bindAfterPop 0`'s
node 1, with `extra` added to the holders of the state after the node. -/
def entryHolderAt (extra : List (Holder T)) : Option Bool := do
  let L := bindAfterPop 0
  let (_, f, .ok _ evs _) ← stepAt L (0, 1) | none
  let b ← L.prog[0]?
  let pass := (analyzeBody cells (L.pr 0) b).pass
  let some a ← pass.ins[1]? | none
  let some o ← pass.outs[1]? | none
  return entryHoldersKept f.act a { o with holders := extra ++ o.holders } evs

#eval expectEq "the holders on entry at bindAfterPop 0's node 1, then with an unbound holder added"
  [entryHolderAt [], entryHolderAt [{ name := "ghost", targets := [] }]] [some true, some false]

/-! ### The roots of the references a state holds valid

`RowOwnersLive` at a write through a reference variable reads that the
own-mode binding a valid reference's location is rooted at is live: the frame
invariant lets a dead binding hold a value whose release does no work. It is
a property of the analysis alone, computed here at every state of the pass of
each accepted case and of the runs above. -/

/-- The states of a program's passes, named by function, node and side, that
hold valid a reference with a location rooted at an own-mode binding the
state holds dead. -/
def deadRooted (L : Lowered) : List String :=
  (List.range L.prog.length).flatMap fun fn =>
    match L.prog[fn]? with
    | none => []
    | some b =>
      let an := analyzeBody cells (L.pr fn) b
      let bad := fun (a : AState T) => a.holders.any fun h =>
        h.invalid.isNone && h.targets.any fun l =>
          match l.root with
          | .binding x => b.isOwn x && !a.live.contains x
          | _ => false
      (List.range b.nodes.length).flatMap fun j =>
        (match (an.pass.ins[j]?).bind id with
         | some a => if bad a then [s!"function {fn} node {j} in"] else []
         | none => []) ++
        (match (an.pass.outs[j]?).bind id with
         | some a => if bad a then [s!"function {fn} node {j} out"] else []
         | none => [])

#eval expectEq "the accepted programs that hold valid a reference rooted at a dead binding"
  ((((cases.filter (·.modelRule.isNone)).map fun c => (c.id.getD "probe", c.low)) ++
      [("rebindAroundPop", rebindAroundPop 1 0), ("indexThroughCover", indexThroughCover 0),
       ("armThenRead", armThenRead eitherWindow), ("unreachedBelow", unreachedBelow),
       ("formThroughRebound", formThroughRebound 0)]).filterMap fun (n, L) =>
    if (deadRooted L).isEmpty then none else some (n, deadRooted L))
  ([] : List (String × List String))

/-! ### A leaf write inside an unused range argument

The caller passes both slots to p and the second slot to q. Only the
version of q's referent changes in the callee [STATE-6]. Adding a read
of that slot through p adds a compared pair to the same call [EFF-5]. -/

def overlappingRangeArgs (readSlot : Bool) : Lowered :=
  { prog := [{
      locals := [("xs", "Array<u64>", .own)],
      nodes := [
        nd [.init "xs" (.leaf (lit (full [u 3, u 7])))] [1],
        nd [.call 1 [.ref (at_ "xs" [.range "Array<u64>" 0 2]), .ref (at_ "xs" [.index "Array<u64>" 1])]
          [at_ "xs" [.index "Array<u64>" 1]] none false] [2],
        nd [.scopeExit [["xs"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Range<u64>", .ref), ("q", "u64", .ref)],
      row := (if readSlot then [rowReads "p"] else []) ++ [rowWrites "q"],
      nodes := [
        nd (if readSlot then [.read (via "p" [.index "Range<u64>" 1])] else []) [1],
        nd [.assign (via "q") (.leaf (lit (u 9))), .scopeExit []] [2],
        nd [retUnit] []] }],
    facts := [(0, .le 0 2), (0, .leLen 2 (B "xs"))] }

#guard premisesHold (overlappingRangeArgs false)
#guard realizedThroughout (checkRun (overlappingRangeArgs false))
#guard rowsMissed (overlappingRangeArgs true) == ["refArgsApart"]

/-! ### The captured length and a write to the first element

The caller passes the same one-element range to p and its first element
to q. The row permits a read of p's captured length [EFF-1]. Giving it
the whole range as a read instead includes the slot q writes [EFF-5]. -/

def rangeLengthArgs (whole : Bool) : Lowered :=
  let r := at_ "xs" [.range "Array<u64>" 0 1]
  let q := r.extend [.index "Slots<u64>" 0]
  { prog := [{
      locals := [("xs", "Array<u64>", .own)],
      nodes := [
        nd [.init "xs" (.leaf (lit (full [u 3])))] [1],
        nd [.call 1 [.ref r, .ref q] [q] none false] [2],
        nd [.scopeExit [["xs"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Range<u64>", .ref), ("q", "u64", .ref)],
      row := [rowReads "p" (if whole then [] else [.measure Layout.len]), rowWrites "q"],
      nodes := [
        nd [.assign (via "q") (.leaf (lit (u 9))), .scopeExit []] [1],
        nd [retUnit] []] }],
    facts := [(0, .le 0 1), (0, .leLen 1 (B "xs"))] }

def rangeLengthEntry : Option Bool := do
  let l := rangeLengthArgs false
  let (m, f, _) ← stepAt l (1, 0)
  let cb ← l.prog[1]?
  let base := Place.binding ([], 0) "xs"
  let slot := base.below [Layout.slots, 0]
  let some (.range b es) := m.store.root? (.binding f.act (entryName "p")) | none
  guard (b == base && es == [slot] && heldTargets m.store (.binding f.act (entryName "q")) == [slot])
  guard (writeEntryPlaces m.store cb f.act == [slot])
  return rowsApartHeld m.store cb f.act

#guard judgedPremisesHold (rangeLengthArgs false)
#eval expectEq "captured length and element write, missing premises" (premisesMissed (rangeLengthArgs false)) []
#guard realizedThroughout (checkRun (rangeLengthArgs false))
#guard (checkRun (rangeLengthArgs false)).exit == some 0
#eval expectEq "whole range and element write" (rowsMissed (rangeLengthArgs true)) ["refArgsApart"]
#eval expectEq "captured length and element write at entry" rangeLengthEntry (some true)
#eval expectEq "captured length and element write, frames" ((checkRun (rangeLengthArgs false)).of "FrameAgrees") []

/-- Compare the declared writes with a copying update's destination
[OP-12]. The body only returns the word. The length entry exercises the
abstract row interface, without assuming a source operation changes the
length of a held range. -/
def rangeLengthUpdate (whole : Bool) : Lowered :=
  let r := at_ "xs" [.range "Array<u64>" 0 1]
  let q := r.extend [.index "Slots<u64>" 0]
  let w := rowWrites "p" (if whole then [] else [.measure Layout.len])
  { prog := [{
      locals := [("xs", "Array<u64>", .own)],
      nodes := [
        nd [.init "xs" (.leaf (lit (full [u 3])))] [1],
        nd [.update q 1 [.ref r] [w.path.subst r]] [2],
        nd [.scopeExit [["xs"]]] [3],
        nd [retStatus 0] []] },
    { params := [("old", "u64", .own), ("p", "Range<u64>", .ref)], result := some "u64",
      row := [w], nodes := [nd [.ret (some (.leaf (bare (B "old")))) none] []] }],
    facts := [(0, .le 0 1), (0, .leLen 1 (B "xs"))] }

def rangeUpdateWrites (whole : Bool) : Option (Bool × Bool) := do
  let l := rangeLengthUpdate whole
  let (m, f, _) ← stepAt l (1, 0)
  let cb ← l.prog[1]?
  let base := Place.binding ([], 0) "xs"
  let slot := base.below [Layout.slots, 0]
  let some (.range b es) := m.store.root? (.binding f.act (entryName "p")) | none
  guard (b == base && es == [slot] && f.dests == [slot])
  let ws := writeEntryPlaces m.store cb f.act
  return (ws == (if whole then [slot] else []), ws.all (apartFromDest f.dests))

#guard judgedPremisesHold (rangeLengthUpdate false)
#eval expectEq "captured length at update, missing premises" (premisesMissed (rangeLengthUpdate false)) []
#guard realizedThroughout (checkRun (rangeLengthUpdate false))
#guard (checkRun (rangeLengthUpdate false)).exit == some 0
#eval expectEq "whole range at update" (rowsMissed (rangeLengthUpdate true)) ["refArgsApart"]
#eval expectEq "whole range writes and destination" (rangeUpdateWrites true) (some (true, false))
#eval expectEq "captured length writes and destination" (rangeUpdateWrites false) (some (true, true))
#eval expectEq "captured length at update, frames" ((checkRun (rangeLengthUpdate false)).of "FrameAgrees") []

/-- At a self transfer compare entry copies with entry copies and
prepared arguments with prepared arguments. The two pairs swap slots.
Changing only the prepared read to the prepared range's own element
makes the whole-range write conflict, but leaves its length apart. -/
def preparedRangeRow (whole same : Bool) : Bool × Bool :=
  let base := Place.binding oneAct "xs"
  let x := base.below [Layout.slots, 0]
  let y := base.below [Layout.slots, 1]
  let act : ActId := ([], 1)
  let b : Body T := {
    params := [("p", "Range<u64>", .ref), ("q", "u64", .ref)]
    row := [rowWrites "p" (if whole then [] else [.measure Layout.len]), rowReads "q"] }
  let s : Store := {
    acts := [act, oneAct]
    roots := [(.binding act (entryName "p"), .range base.run [x]), (.binding act (entryName "q"), .ref y),
      (.binding act (tempName "arg" 0), .range base.run [y]),
      (.binding act (tempName "arg" 1), .ref (if same then y else x))] }
  (rowsApartHeld s b act, writeEntryPlaces s b act == (if whole then [x, y] else []))

#eval expectEq "prepared range length, swapped ranges, overlapping prepared pair"
  [preparedRangeRow false true, preparedRangeRow true false, preparedRangeRow true true]
  [(true, true), (true, true), (false, true)]

/-- Test the entry and prepared-pair comparison in isolation. A range
length is independent of each slot's contents, but replacing their
container loses the selected positions. The empty case has no element
type to protect here. Its captured base is checked separately. -/
private def lengthAgainstWrite (prepared : Bool) : List Bool :=
  let base := Place.binding oneAct "xs"
  let x := base.below [Layout.slots, 0]
  let y := base.below [Layout.slots, 1]
  let act : ActId := ([], 1)
  let b : Body T := {
    params := [("p", "Range<u64>", .ref), ("q", "u64", .ref)]
    row := [rowReads "p" [.measure Layout.len], rowWrites "q"] }
  let p := if prepared then tempName "arg" 0 else entryName "p"
  let q := if prepared then tempName "arg" 1 else entryName "q"
  let pair := fun es w => rowsApartHeld {
    acts := [act, oneAct]
    roots := [(.binding act p, .range base.run es), (.binding act q, .ref w)] } b act
  [pair [x] base, pair [x] x, pair [x] y, pair [] base]

#eval expectEq "range length beside container, element and sibling writes, then empty range"
  [lengthAgainstWrite false, lengthAgainstWrite true]
  [[false, true, true, true], [false, true, true, true]]

/-! ## Block D's row obligations (#1010)

### A claim in place of a reference binding

Both rows leave the same reference in the store. Only the ordinary write
records its formation. A claim of a one-word cell [SHARE-3] cannot realize
this write to a reference variable [REF-1]. -/

def rebindFromX (target : String) : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .init "y" (.leaf (lit (u 2)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.formRef "r" (B target)] [3],
        nd [.scopeExit [["x", "y", "r"]]] [4],
        nd [retStatus 0] []] }] }

def rebindXY : Lowered := rebindFromX "y"

def claimRebind : Lowered :=
  { rebindXY with
    patch := [((0, 2), fun
      | .write p v next => .claim p (fun _ => some v) (fun _ => next)
      | row => row)] }

/-- The holder changes from x to y. Does the row record the new binding? -/
def rebindRecord (L : Lowered) : Option Bool := do
  let (m, f, .ok store evs _) ← stepAt L (0, 2) | none
  let root := Root.binding f.act "r"
  let y := Place.binding f.act "y"
  guard (heldTargets m.store root == [Place.binding f.act "x"] && heldTargets store root == [y])
  let b ← L.prog[0]?
  let pass := (analyzeBody cells (L.pr 0) b).pass
  let some a ← pass.ins[2]? | none
  let some o ← pass.outs[2]? | none
  let some h := o.holders.find? (·.name == "r") | none
  guard (h.invalid.isNone && !a.holders.contains h)
  return evs.any fun
    | .refBind r ts base => r == root && ts == [y] && base == ⟨none, []⟩
    | .access .. => false

#guard premisesHold claimRebind && agreesIn claimRebind (0, 2) (fun _ s => s)
#guard realizedThroughout (checkRun rebindXY) && rebindRecord rebindXY == some true
#guard rebindRecord claimRebind == some false
#eval expectEq "claimRebind's first unrealized access" (firstUnrealized claimRebind)
  (some "function 0 node 2")

/- Forming `r = &x` again still requires a binding record [REF-1]. A
claim that writes nothing leaves the right target in the store and
passes the check on the claim's value. Only its destination rules it out. -/
def claimKeepsRef : Lowered :=
  { (rebindFromX "x") with
    patch := [((0, 2), fun
      | .write p _ next => .claim p (fun _ => none) (fun _ => next)
      | row => row)] }

#guard realizedThroughout (checkRun (rebindFromX "x"))
#guard premisesHold claimKeepsRef && agreesIn claimKeepsRef (0, 2) (fun _ s => s)
#guard (match stepAt claimKeepsRef (0, 2) with
  | some (m, f, .ok store [.access a none] _) =>
    let r := Place.binding f.act "r"
    let x := Place.binding f.act "x"
    match m.store.get? r, store.get? r with
    | some (.ref p _), some (.ref q _) => a.claim && a.place == r && p == x && q == x
    | _, _ => false
  | _ => false)
#eval expectEq "claim leaves the target unchanged without recording its formation"
  (firstUnrealized claimKeepsRef) (some "function 0 node 2")

/-- Enter the same atomic statement twice through two handles of the same
object. The first binding has left scope by the second entry. -/
def atomicTwice : Lowered :=
  { prog := [{
      locals := [("h", "Shared", .own), ("g", "Shared", .own), ("r", "Shared", .ref),
        ("v", "u64", .ref), ("again", "bool", .own)],
      nodes := [
        nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
        nd [.handle "g" (B "h")] [2],
        nd [.init "again" (.leaf (lit (bool true))), .formRef "r" (B "h")] [3],
        nd [.atomicBegin "v" (via "r") []] [4],
        nd [.read (via "v")] [5],
        nd [.atomicEnd "v"] [6],
        nd [.scopeExit [["v"]]] [7],
        nd [.branch (B "again")] [8, 9],
        nd [.formRef "r" (B "g"), .assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["r", "again", "g", "h"]]] [10],
        nd [retStatus 0] []] }] }

/-- On the visit through g, leave the old reference in place with no
binding record. Only the write of the atomic binding differs. -/
def atomicClaim : Lowered :=
  { atomicTwice with patch := [((0, 3), fun
      | .read p k => .read p fun r =>
        match k r with
        | .read q next => .read q fun h =>
          match q.root, next h with
          | .binding _ "g", .write dest _ rest => .claim dest (fun _ => none) (fun _ => rest)
          | _, row => row
        | row => row
      | row => row)] }

-- The harness keeps running past a failed realization check. The stale
-- reference still fails trace validity at the read in that unchecked run.
#eval expectEq "atomic entry through the same object twice: ordinary write and claim"
  (let good := checkRun atomicTwice 40
   let bad := checkRun atomicClaim 40
   (premisesHold atomicTwice && premisesHold atomicClaim, good.findings,
    good.machine.ended.isSome && bad.machine.ended.isSome, bad.of "realizes",
    bad.of "RowEntryHolder", bad.of "StaticValidityIsRefValid"))
  (true, [], true, ["function 0 node 3: what it leaves"], [],
    ["function 0 node 4: v", "function 0 node 5: v"])

-- Keep the guarded entry's accesses, control and resulting store fixed.
-- Only the record for this activation's whole state can witness the
-- binding the guard reads [SHARE-2, REF-2].
private def guardedEntryRecords : Option (List Bool) := do
  let l : Lowered := { prog := [{
    locals := [("h", "Shared", .own), ("v", "u64", .ref)],
    nodes := [nd [.share "h" (.leaf (lit (u 1))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") [via "v"]] [2],
      nd [.atomicEnd "v"] [3], nd [.scopeExit [["v"], ["h"]]] [4], nd [retStatus 0] []] }] }
  let (m, f, .ok store rows ctl) ← stepAt l (0, 1) | none
  let (c, a, node) ← nodeAt? cells l.prog l.pr 0 1
  let some (.refBind r [p] ⟨none, []⟩) := rows.getLast? | none
  let check := fun es => stepLeaves c l.prog Sym.own m.store f.act (stepStoreBefore l m) a node store es ctl
  let other := Root.binding (f.act.1, f.act.2 + 1) "v"
  return [check rows, check (rows.dropLast ++ [.refBind other [p] ⟨none, []⟩]),
    check (rows.dropLast ++ [.refBind r [p] ⟨some p.run, []⟩]),
    check (rows ++ [.refBind other [p] ⟨none, []⟩]), check rows.dropLast]

#eval expectEq "guarded atomic: whole state, other activation, range, extra record, missing record"
  guardedEntryRecords (some [true, false, false, false, false])

/- A claim on the value written by an assignment has no reference to
record. This checks the scope of the ownership premise alone [REF-1]. -/
def scalarClaim (n : Nat) (result : Held → Option Held) : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.assign (B "x") (.leaf (lit (u n))), .scopeExit []] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] }],
    patch := [((0, 1), fun
      | .read p k => .read p fun h =>
        match k h with
        | .write tmp old (.write q v next) => .write tmp old (.claim q (fun _ => result v) (fun _ => next))
        | row => row
      | row => row)] }

def claimValue : Lowered := scalarClaim 2 some

#guard premisesHold claimValue
#guard (match stepAt claimValue (0, 1) with
  | some (_, f, .ok store evs _) =>
    let x := Place.binding f.act "x"
    (RowEvent.accesses evs).any (fun a => a.claim && a.place == x) &&
      (store.get? x).map natOf == some 2
  | _ => false)
#eval expectEq "claim outside a reference binding" (firstUnrealized claimValue) none

/-- The scalar already holds the assigned value, so the claim can leave
it unchanged without missing a reference formation. -/
def claimKeepsValue : Lowered := scalarClaim 1 (fun _ => none)

#guard premisesHold claimKeepsValue
#guard (match stepAt claimKeepsValue (0, 1) with
  | some (m, f, .ok store evs _) =>
    let x := Place.binding f.act "x"
    (m.store.get? x).map natOf == some 1 && (store.get? x).map natOf == some 1 &&
      evs.any fun
        | .access a none => a.claim && a.place == x
        | _ => false
  | _ => false)
#guard (checkRun claimKeepsValue).exit == some 0
#eval expectEq "claim leaves a scalar unchanged" (firstUnrealized claimKeepsValue) none

/-! ### A claim just before scope exit

The analysis has removed `x` from the live bindings, but the store still
holds it until the control releases it. A claim writes a word [SHARE-3].
It cannot put a reference there, even when no event forms one [REF-1]. -/

def claimAtExit (value : Place → Held) : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .assign (B "x") (.leaf (lit (u 2))),
          .scopeExit [["x"]]] [1],
        nd [retStatus 0] []] }],
    patch := [((0, 0), fun
      | .write init v (.read p k) => .write init v (.read p fun h =>
        match k h with
        | .write tmp old (.write x _ next) =>
          .write tmp old (.claim x (fun _ => some (value x)) (fun _ => next))
        | row => row)
      | row => row)] }

def claimRepeatedSlot : Lowered := claimAtExit fun b =>
  let q := b.below [Layout.slots, 0]
  .range b.run [q, q]

#guard premisesHold claimRepeatedSlot && agreesIn claimRepeatedSlot (0, 0) (fun _ s => s)
#guard (match stepAt claimRepeatedSlot (0, 0), claimRepeatedSlot.prog[0]? with
  | some (_, f, .ok store evs ctl), some b =>
    let x := Place.binding f.act "x"
    let q := x.below [Layout.slots, 0]
    let old := Place.binding f.act (tempName "old" 1)
    match store.get? x, (analyzeBody cells (claimRepeatedSlot.pr 0) b).pass.outs[0]? with
    | some (.range base es _), some (some o) =>
      base == x && es == [q, q] && (RowEvent.accesses evs).any (fun a => a.claim && a.place == x) &&
        ctl.releasedPlaces == [old, x] && !o.live.contains "x" && fitsIn cells store b f.act [] o &&
        passedRefsOutside store f.act && !rangesWellFormed store && !heldWellFormed store f.act
    | _, _ => false
  | _, _ => false)
#guard (let r := checkRun (claimAtExit fun _ => .owned (u 2))
        r.exit == some 0 && realizedThroughout r && (r.of "RowEventsAgree").isEmpty)
#eval expectEq "claim writes a range naming one slot twice" (firstUnrealized claimRepeatedSlot)
  (some "function 0 node 0")
#eval expectEq "claim writes a plain reference before release" (firstUnrealized (claimAtExit Held.ref))
  (some "function 0 node 0")

/-! ### An undeclared owner introduced on a return row

With no successor, no later node can check that this live name has a
declaration. The heap aggregate needs a release [EXEC-6, OWN-17]. -/

def undeclaredOnReturn : Lowered :=
  { prog := [{ nodes := [nd [.init "x" (.agg true 0 []), .ret none none] []] }] }

#guard agreesIn undeclaredOnReturn (0, 0) (fun _ s => s)
#guard realizedThroughout (checkRun undeclaredOnReturn)
#guard (match stepAt undeclaredOnReturn (0, 0), undeclaredOnReturn.prog[0]? with
  | some (_, f, .ok store _ (.ret [])), some b =>
    match (analyzeBody cells (undeclaredOnReturn.pr 0) b).pass.outs[0]?, store.root? (.binding f.act "x") with
    | some (some o), some v => o.live.contains "x" && v.releaseWork && !ownersLive store b f.act [] [] o
    | _, _ => false
  | _, _ => false)
#eval expectEq "undeclaredOnReturn's program premises and unformed nodes"
  (premisesHold undeclaredOnReturn, unformedNodes undeclaredOnReturn) (false, [(0, 0)])

/-! ### Release work after a row [OWN-13, STOR-3, FN-1]

Check the ownership conjunct itself, with the destinations and releases
of the control the machine actually reached. -/

def rowOwnership (L : Lowered) (pt : Pt) : Option Bool :=
  match stepAt L pt, L.prog[pt.1]? with
  | some (_, f, .ok store _ ctl), some b =>
    (((analyzeBody cells (L.pr pt.1) b).pass.outs[pt.2]?).bind id).map fun o =>
      ownersLive store b f.act ctl.pendingDest ctl.releasedPlaces o
  | _, _ => none

/-- The same field is covered by a struct destructuring, with its release. -/
def structCover : Lowered :=
  let b := structArm.prog.getD 0 {}
  let n := nd [.destructure (mv (B "parcel")) [] [0], .scopeExit []] [2]
  { structArm with prog := [{ b with nodes := b.nodes.set 1 n }] }

#guard agreesIn structArm (0, 1) (fun _ s => s)
#guard rowOwnership structArm (0, 1) == some false
#guard premisesHold structCover && realizedThroughout (checkRun structCover)
#guard rowOwnership structCover (0, 1) == some true

/-- Variant 0 has one field. Even a payload with no heap allocation
has a release in the control for its covered temporary [OWN-13]. -/
def eitherCover : Lowered :=
  { prog := [{
      locals := [("e", "Either", .own)],
      nodes := [
        nd [.init "e" (.leaf (lit eitherWindow))] [1],
        nd [.select (mv (B "e")) 0 [] [0], .scopeExit []] [2],
        nd [retStatus 0] []] }] }

#guard premisesHold eitherCover
#guard realizedThroughout (checkRun eitherCover)
#guard rowOwnership eitherCover (0, 1) == some true
#guard (match stepAt eitherCover (0, 1) with
  | some (_, f, .ok store _ ctl) =>
    let q := Place.binding f.act (coverName 0 0)
    match store.get? q with
    | some (.owned v) => some v == eitherWindow.at? [0] && ctl.releasedPlaces == [q]
    | _ => false
  | _ => false)

def missingStructField : Lowered :=
  let b := structCover.prog.getD 0 {}
  let n := nd [.destructure (mv (B "parcel")) [] [1], .scopeExit []] [2]
  { structCover with prog := [{ b with nodes := b.nodes.set 1 n }] }

/-- The displaced field is held in the old-value temporary [WIN-4].
Only the declared type changes, so the second graph lacks its field type. -/
def displacedField (ty : T) : Lowered :=
  { prog := [{
      locals := [("parcel", ty, .own)],
      nodes := [
        nd [.init "parcel" (.agg false 0 [lit (boxed (u 1))]),
          .assign (at_ "parcel" [.field 0]) (.leaf (lit (boxed (u 2)))),
          .scopeExit [["parcel"]]] [1],
        nd [retStatus 0] []] }] }

#guard premisesHold (displacedField "Holder") && realizedThroughout (checkRun (displacedField "Holder"))
#guard rowOwnership (displacedField "Holder") (0, 0) == some true
#guard agreesIn (displacedField "u64") (0, 0) (fun _ s => s)
-- A fresh field step's parent is checked against its declared type
-- (`RowEdit.parentFits`), and `parcel` is declared `u64`, so the step
-- does not realize its node; the old value it leaves is still unreleased.
#eval expectEq "the field step of a u64 binding" (firstUnrealized (displacedField "u64"))
  (some "function 0 node 0")
#guard rowOwnership (displacedField "u64") (0, 0) == some false
#guard (match stepAt (displacedField "u64") (0, 0) with
  | some (_, f, .ok store _ ctl) =>
    let old := Place.binding f.act (tempName "old" 1)
    match store.get? old with
    | some (.owned v) => v == boxed (u 1) && !ctl.releasedPlaces.contains old
    | _ => false
  | _ => false)

/-- A scalar is initialized in the same row as the call that replaces it.
Only the initial write differs in the second run. -/
def scalarBeforeCall : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .call 1 [] [] (some "x") false] [1],
        nd [.scopeExit [["x"]]] [2],
        nd [retStatus 0] []] },
    { result := some "u64", nodes := [nd [.ret (some (.leaf (lit (u 2)))) none] []] }] }

def boxBeforeCall : Lowered :=
  { scalarBeforeCall with patch := [((0, 0), patchRow (fun _ _ => .owned (boxed (u 1))) id)] }

#guard premisesHold scalarBeforeCall && realizedThroughout (checkRun scalarBeforeCall)
#guard rowOwnership scalarBeforeCall (0, 0) == some true
#guard premisesHold boxBeforeCall && agreesIn boxBeforeCall (0, 0) (fun _ s => s)
#guard rowOwnership boxBeforeCall (0, 0) == some false
#guard (match stepAt boxBeforeCall (0, 0), boxBeforeCall.prog[0]? with
  | some (_, f, .ok store _ ctl), some b =>
    let x := Place.binding f.act "x"
    match ((analyzeBody cells (boxBeforeCall.pr 0) b).pass.outs[0]?).bind id, store.get? x with
    | some o, some (.owned v) => ctl.pendingDest == [x] && v == boxed (u 1) &&
      ownersLive store b f.act [] ctl.releasedPlaces o
    | _, _ => false
  | _, _ => false)

/-- Separate a node formation failure from the other program premises. -/
def onlyNodeFormation (L : Lowered) : Bool :=
  accepted cells L.pr L.prog && programArgsApart cells L.pr L.prog &&
    (premisesMissed L).isEmpty && L.prog.all Body.edgesFormed &&
    scopesClosed cells L.pr L.prog && resultsLandDead cells L.pr L.prog && rowsOnRefParams L.prog &&
    !premisesHold L

-- The field type belongs to event typing for both kinds of cover.
#eval expectEq "a covered temporary without a variant field type"
  (programFormed cells structArm.pr structArm.prog, unformedNodes structArm, callsTyped cells structArm.prog)
  (true, [], false)
#eval expectEq "a covered temporary without a struct field type"
  (programFormed cells missingStructField.pr missingStructField.prog, unformedNodes missingStructField,
    callsTyped cells missingStructField.prog)
  (true, [], false)
#guard missesOnly structArm ["callsTyped"] && missesOnly missingStructField ["callsTyped"]
-- The layout premise of `callsTyped` [TYPE-2] refuses the field step of
-- a `u64` binding too.
#eval expectEq "a displaced temporary without a field type"
  (premisesMissed (displacedField "u64"), unformedNodes (displacedField "u64")) (["callsTyped"], [(0, 0)])

/-- The assignment's root has no declaration. The typed edit check runs
only on a successful row, so it cannot supply the missing formation fact. -/
private def displacedUndeclared : Lowered :=
  { prog := [{ nodes := [
      nd [.assign (at_ "parcel" [.field 0]) (.leaf (lit (u 1)))] [1],
      nd [retStatus 0] []] }] }

#eval expectEq "the displaced field of an undeclared binding"
  (let L := displacedUndeclared
   let r := checkRun L
   let stuckAtAssignment := (stepAt L (0, 0)).any fun
     | (_, _, .stuck _) => true
     | _ => false
   (onlyNodeFormation L && L.prog.all Body.atomicsFormed,
    unformedNodes L, stuckAtAssignment && r.stuck L, realizedThroughout r))
  (true, [(0, 0)], true, true)

-- The initialization writes a box where its source is the word 1, which
-- realization refuses at that step (`writesMatchSources`); in `pendingMisfit`
-- an exchange writes the misfit instead.
#eval expectEq "a box awaiting overwrite by a call" (firstUnrealized boxBeforeCall)
  (some "function 0 node 0: what it writes")

/-- In a copying update the argument fits but the pending target still
has to hold a scalar if it holds anything [OP-12]. Keep the argument
fixed so the check on the argument alone cannot detect the box. -/
def scalarBeforeUpdate : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .update (B "x") 1 [] []] [1],
        nd [.scopeExit [["x"]]] [2],
        nd [retStatus 0] []] },
    { params := [("a", "u64", .own)], result := some "u64",
      nodes := [nd [.ret (some (.leaf (bare (B "a")))) none] []] }] }

def boxBeforeUpdate : Lowered :=
  { scalarBeforeUpdate with
    patch := [((0, 0), patchRow (fun _ _ => .owned (boxed (u 1))) fun
      | .call e [(x, _)] d r => .call e [(x, .owned (u 1))] d r
      | c => c)] }

#guard premisesHold scalarBeforeUpdate && realizedThroughout (checkRun scalarBeforeUpdate)
#guard rowOwnership scalarBeforeUpdate (0, 0) == some true
#guard premisesHold boxBeforeUpdate && agreesIn boxBeforeUpdate (0, 0) (fun _ s => s)
#guard rowOwnership boxBeforeUpdate (0, 0) == some false
#eval expectEq "a box awaiting overwrite by a copying update" (firstUnrealized boxBeforeUpdate)
  (some "function 0 node 0: what it writes")

/-! ### Projecting a field from the reference binding itself [REF-1, OWN-17]

Two backedges bind `r` to different fields. With the referent step they
contribute a cover of `slots`. Without it they contribute a cover of
`pair`, the reference variable. The run takes the exit on the first
visit, with `r` still naming field 0. The exchange is with `z`, another
binding: a cover of `slots` may equal or hold `slots.1`, so an exchange with
that field would miss the argument premise too [OP-11]. As for `headSwap`,
supply the row for the exchange. Vary only the destination of its first
write. -/

def swapThroughCover (throughRef writeBinding : Bool) : Lowered :=
  let field := fun i => if throughRef then via "pair" [.field i] else at_ "pair" [.field i]
  { prog := [{
      locals := [("x", "Shared", .own), ("y", "Shared", .own), ("z", "Shared", .own), ("slots", "RingSlots", .own),
        ("pair", "RingSlots", .ref), ("r", "Shared", .ref)],
      nodes := [
        nd [.share "x" (.leaf (lit (u 0))) "u64"] [1],
        nd [.share "y" (.leaf (lit (u 1))) "u64"] [2],
        nd [.share "z" (.leaf (lit (u 2))) "u64"] [3],
        nd [.init "slots" (.agg false 0 [mv (B "x"), mv (B "y")]),
          .formRef "pair" (B "slots"), .formRef "r" (at_ "slots" [.field 0])] [4],
        nd [] [5, 6, 7],
        nd [.swap (via "r") (B "z")] [8],
        nd [.formRef "r" (field 0)] [] (some 4),
        nd [.formRef "r" (field 1)] [] (some 4),
        nd [.scopeExit [["x", "y", "z", "slots", "pair", "r"]]] [9],
        nd [retStatus 0] []] }],
    patch := [((0, 5), fun _ =>
      let root := Place.binding ([], 0)
      let p := (root "slots").below [0]
      let q := root "z"
      let dest := if writeBinding then root "pair" else p
      .read (root "r") fun _ => .read p fun a => .read q fun b =>
        .write dest b (.write q a (.finish (.goto (0, 8)))))] }

def coverWritesBinding : Lowered := swapThroughCover false true

#guard (let good := swapThroughCover true false
        premisesHold good && realizedThroughout (checkRun good) &&
          agreesIn good (0, 5) (fun _ s => s) && rowOwnership good (0, 5) == some true)
#eval expectEq "a cover of the referent cannot write the reference binding"
  (firstUnrealized (swapThroughCover true true)) (some "function 0 node 5")
#guard agreesIn coverWritesBinding (0, 5) (fun _ s => s)
#guard rowOwnership coverWritesBinding (0, 5) == some false
#guard rowOwnership (swapThroughCover false false) (0, 5) == some true
#guard (match stepAt coverWritesBinding (0, 5), coverWritesBinding.prog[0]? with
  | some (m, f, .ok store _ ctl), some b =>
    let pair := Place.binding f.act "pair"
    let slots := Place.binding f.act "slots"
    match m.store.get? pair, m.store.get? (Place.binding f.act "z"), store.get? pair,
        ((analyzeBody cells (coverWritesBinding.pr 0) b).pass.ins[5]?).bind id with
    | some (.ref p), some (.owned (.handle o)), some (.owned (.handle o')), some st =>
      p == slots && o == o' && !ctl.releasedPlaces.contains pair &&
        (resolve st (via "r")).any fun
          | .cover a _ _ _ => a == B "pair"
          | _ => false
    | _, _, _, _ => false
  | _, _ => false)
#eval expectEq "a handle written to the reference binding through a cover"
  (premisesHold coverWritesBinding && realizedThroughout (checkRun coverWritesBinding)) false
-- The exchange's write must be at a place `r^` selects (`accessHeld`),
-- and the binding `pair` is none.
#eval expectEq "the write of the reference binding" (firstUnrealized coverWritesBinding)
  (some "function 0 node 5")
-- The analysis holds no reference variable live, so the header's summary
-- of `r`, a cover of `pair`, also holds `r` invalid there [REF-1] and the
-- exchange through it is refused; node formation refuses the two
-- projections themselves, and the typing of formations refuses their roots,
-- a reference variable with no referent step (`slotRootTyped` in `callsTyped`).
#eval expectEq "field projections without the referent step on both backedges"
  (rejectionsOf coverWritesBinding, validAt coverWritesBinding 0 4 "r",
    programArgsApart cells coverWritesBinding.pr coverWritesBinding.prog &&
      premisesMissed coverWritesBinding == ["callsTyped"] && coverWritesBinding.prog.all Body.edgesFormed &&
      scopesClosed cells coverWritesBinding.pr coverWritesBinding.prog &&
      resultsLandDead cells coverWritesBinding.pr coverWritesBinding.prog &&
      rowsOnRefParams coverWritesBinding.prog,
    unformedNodes coverWritesBinding)
  (["REF-2 at node 5"], false, true, [(0, 6), (0, 7)])

/-! ### An exchange at a field of an undeclared binding [OP-11]

Every other event that writes into existing storage has its place typed
(`evTyped`, `Ev.temporariesTyped`) or writes a binding whole, which node
formation declares own. Nothing judged an exchange's places: one at a
field of a binding the body does not declare met every premise, and no
judgment reads that root's liveness. No run holds such a binding, but only
an invariant over the whole run shows it, while ownership after a row reads
the frame it starts from. An exchange is of two places of one type [OP-11]. -/

def swapUndeclared : Lowered :=
  { prog := [{
      locals := [("x", "Pair", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [u 1, u 2])))] [1],
        nd [.swap (at_ "z" [.field 0]) (at_ "x" [.field 1])] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] }] }

#eval expectEq "an exchange at a field of an undeclared binding"
  (judgedPremisesHold swapUndeclared, premisesMissed swapUndeclared) (true, ["callsTyped"])

/-! ### A loop summary kept from a pass that rejected a formation [REF-1]

`q` names `e.0` on entry to the first loop, whose body rebinds it to
`e.1`, so from the second pass on it is the cover `e.**`. The payload
formation through `q` asks for the variant of `e.0` when `q` is a path
and for the variant of `q^` when it is a cover, and only the latter is
proved. In the first pass both formations of `x` are refused, so `x`
reaches the second header invalid and its backedge brings `y`, which
`addBack` keeps while the header holds `x` invalid. In the last pass
`x` enters valid, and the settled summary still holds `y`, which is not
live at the header. Without a rule against it the header held `x` valid
there, and a write through `x^` redirected to `y` left a box in the dead
binding with no release (`LEAN-L4.md`, block D's ownership after a
row). A reference whose header summary names a binding not live at the
header is not valid there. The machine takes the exit at both headers. -/

def staleSummary : Lowered :=
  { prog := [{
      locals := [("e", "PairE", .own), ("t", "u64", .own), ("y", "u64", .own),
        ("q", "E", .ref), ("x", "u64", .ref)],
      nodes := [
        nd [.init "e" (.agg false 0 [lit (strct [u 1, u 2]), lit (strct [u 3, u 4])]),
          .formRef "q" (at_ "e" [.field 0]), .init "t" (.leaf (lit (u 0))), .formRef "x" (B "t")] [1],
        nd [.scopeExit [["t"]]] [2],
        nd [] [4, 3],
        nd [.formRef "q" (at_ "e" [.field 1])] [] (some 2),
        nd [.formRef "x" (via "q" [.payload 0 0])] [5],
        nd [] [7, 6],
        nd [.init "y" (.leaf (lit (u 5))), .formRef "x" (B "y"), .formRef "x" (via "q" [.payload 0 0]),
          .scopeExit [["y"]]] [] (some 5),
        nd [.scopeExit [["e", "y", "q", "x"]]] [8],
        nd [retStatus 0] []] }],
    facts := [(0, .variant (via "q") 0)] }

/-- Whether node `j`'s entry state holds `x` valid with a location rooted
at `y` while `y` is not live, and whether the settled summary there has
such a location. -/
def validTargetDead (L : Lowered) (j : Nat) (x y : String) : Bool × Bool :=
  match L.prog[0]? with
  | some b =>
    let rooted := fun (h : Holder T) => h.targets.any (·.root == .binding y)
    let atHead := match ((analyzeBody cells (L.pr 0) b).pass.ins[j]?).bind id with
      | some a => a.holders.any (fun h => h.name == x && h.invalid.isNone && rooted h) && !a.live.contains y
      | none => false
    let ex := (settle cells (L.pr 0) b (summaryFuel b) []).2.1
    (atHead, ((summaryAt ex j).find? (·.name == x)).any fun g => g.invalid.isNone && rooted g)
  | none => (false, false)

-- The summary still names `y`; the header holds `x` invalid, and nothing
-- uses `x` before rebinding it.
#eval expectEq "the header of the stale summary"
  (accepted cells staleSummary.pr staleSummary.prog, premisesHold staleSummary,
    unformedNodes staleSummary, validAt staleSummary 0 5 "x", validTargetDead staleSummary 5 "x" "y",
    firstUnrealized staleSummary)
  (true, true, [], false, (false, true), none)

/-- The same loops over boxes, with an assignment through `x^` that opens
the second body. The machine enters that body once. With `redirect`, the
assignment's write goes to `y`, a location the header's summary of `x`
holds, instead of the payload `x` names. With `both`, the derivation also
proves the variant of `e.0`. -/
def staleWrite (redirect : Bool) (both : Bool := false) : Lowered :=
  let root := Place.binding ([], 0)
  let src := (root "e").below [0, 0]
  let rec move : Row Pt → Row Pt
    | .read p k => .read p fun h => move (k h)
    | .consume p k mark => .consume p (fun h => move (k h)) mark
    | .write p v next => .write (if p == src then root "y" else p) v (move next)
    | .claim p u k => .claim p u fun h => move (k h)
    | r => r
  { prog := [{
      locals := [("e", "PairEB", .own), ("t", "Box<u64>", .own), ("y", "Box<u64>", .own),
        ("q", "EB", .ref), ("x", "Box<u64>", .ref)],
      nodes := [
        nd [.init "e" (.agg false 0 [lit (strct [boxed (u 1)]), lit (strct [boxed (u 2)])]),
          .formRef "q" (at_ "e" [.field 0]), .init "t" (.leaf (lit (boxed (u 0)))), .formRef "x" (B "t")] [1],
        nd [.scopeExit [["t"]]] [2],
        nd [] [4, 3],
        nd [.formRef "q" (at_ "e" [.field 1])] [] (some 2),
        nd [.formRef "x" (via "q" [.payload 0 0])] [5],
        nd [] [6, 8],
        nd [.assign (via "x") (.leaf (lit (boxed (u 9)))), .scopeExit []] [7],
        nd [.init "y" (.leaf (lit (boxed (u 5)))), .formRef "x" (B "y"), .formRef "x" (via "q" [.payload 0 0]),
          .scopeExit [["y"]]] [] (some 5),
        nd [.scopeExit [["e", "y", "q", "x"]]] [9],
        nd [retStatus 0] []] }],
    facts := (0, .variant (via "q") 0) :: (if both then [(0, .variant (at_ "e" [.field 0]) 0)] else []),
    patch := if redirect then [((0, 6), move)] else [] }

-- The assignment uses `x`, which the header holds invalid.
#eval expectEq "the assignment through x^ after the stale summary"
  (rejectionsOf (staleWrite true), validAt (staleWrite true) 0 5 "x") (["REF-2 at node 6"], false)

/-- Why the analysis holds reference `x` invalid on entry to node `j` of
function 0. -/
def invalidAt (L : Lowered) (j : Nat) (x : String) : Option String :=
  match L.prog[0]? with
  | some b =>
    (((analyzeBody cells (L.pr 0) b).pass.ins[j]?).bind id).bind fun a =>
      (a.holders.find? (·.name == x)).bind (·.invalid)
  | none => none

/-- `staleSummary` with the variant of `e.0` proved too. -/
def staleSummaryBoth : Lowered :=
  { staleSummary with facts := staleSummary.facts ++ [(0, .variant (at_ "e" [.field 0]) 0)] }

-- With both variant facts no pass refuses a formation of `x`, so the
-- header holds `x` valid and its summary names no `y`.
#eval expectEq "the stale summary's loops with the variant of e.0 proved"
  (premisesHold staleSummaryBoth, validAt staleSummaryBoth 0 5 "x",
    validTargetDead staleSummaryBoth 5 "x" "y", firstUnrealized staleSummaryBoth)
  (true, true, (false, false), none)

-- The second header holds `x`, which its loop rebinds, as a cover of `e`
-- with no suffix [REF-1]. The write through `x^` may then write a proper
-- prefix of `q`'s target and ends `q`'s validity, so the formation
-- through `q` at node 7 is refused and `x` comes back from the backedge
-- ended by `y`'s scope exit. The unredirected assignment keeps ownership.
#eval expectEq "the same loops with the variant of e.0 proved"
  (rejectionsOf (staleWrite false true), validAt (staleWrite false true) 0 5 "q",
    invalidAt (staleWrite false true) 5 "x", rowOwnership (staleWrite false true) (0, 6))
  (["REF-2 at node 6", "REF-2 at node 7"], false, some "its root left scope", some true)

/-! ### The value and destination of an update -/

/-- The update in `updateRuns` takes the old value of `cell` and then
`extra`. Pass them in reverse order, keeping the names and destination.
Both fit the first parameter's type, but only the first came from the
target [OP-12]. -/
def swappedUpdateArgs : Lowered :=
  { updateRuns.low with
    patch := [((0, 2), patchRow (fun _ v => v) fun ctl =>
      match ctl with
      | .call e ((x, a) :: (y, b) :: rest) d r => .call e ((x, b) :: (y, a) :: rest) d r
      | c => c)] }

#guard premisesHold swappedUpdateArgs
#guard realizedThroughout (checkRun updateRuns.low)
#eval expectEq "swappedUpdateArgs' first unrealized step" (firstUnrealized swappedUpdateArgs)
  (some "function 0 node 2: what it leaves")

/-- Keep the two real consumptions and their static locations fixed.
Change only the marks, or only the destination supplied for comparison.
The latter isolates this check from the control's location check. For the
second access alone, use its own place as the destination so only its
static role can rule out the mark. -/
def updateAccessChecks : Option (List Bool × List Bool) := do
  let (m, f, .ok _ evs ctl) ← stepAt updateRuns.low (0, 2) | none
  let some (c, st, node) := nodeAt? cells updateRuns.low.prog updateRuns.low.pr 0 2 | none
  let [a, b] := RowEvent.accesses evs | none
  let expected := nodeAccesses (keyWidths (valOf [] f.act)) c st node.evs
  let [_, second] := expected | none
  guard (a.kind == .consume && a.updateTarget && b.kind == .consume && !b.updateTarget &&
    a.place != b.place && ctl.pendingDest == [a.place])
  let check := fun (x y : Bool) (dests : List Place) =>
    accessesMatch cells (valOf [] f.act) m.store (stepStoreBefore updateRuns.low m) f.act dests
      [{ a with updateTarget := x }, { b with updateTarget := y }] expected
  let ordinary := fun (mark : Bool) => (stepStoreBefore updateRuns.low m 1).any fun now =>
    accessMatches cells (valOf [] f.act) m.store now f.act [b.place] { b with updateTarget := mark } second
  return ([check true false ctl.pendingDest, check false false ctl.pendingDest,
    check true true ctl.pendingDest, check false true ctl.pendingDest, check true false [b.place]],
    [ordinary false, ordinary true])

#eval expectEq "update marks (row, ordinary access without and with mark)"
  updateAccessChecks (some ([true, false, false, false, false], [true, false]))

/-! ### An atomic update of a place a reference names

The update consumes the old value and leaves a hole while the callee
runs. Its effect on references is a write [OP-12, REF-2]. -/

def keepInner : Body T :=
  { params := [("old", "Inner", .own)], result := some "Inner",
    nodes := [nd [.ret (some (.leaf (mv (B "old")))) none] []] }

/-- `s = &x`, `set x = f(move x)`, then a read of `s^.0`. -/
def updateUnderRef : Lowered :=
  { prog := [{
      locals := [("x", "Inner", .own), ("s", "Inner", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [u 1])))] [1],
        nd [.formRef "s" (B "x")] [2],
        nd [.update (B "x") 1 [] []] [3],
        nd [.read (via "s" [.field 0])] [4],
        nd [.scopeExit [["x", "s"]]] [5],
        nd [retStatus 0] []] },
    keepInner] }

/-- Both the waiting and resumed frames must agree. A stuck run cannot
pass just by having no finding after the update. -/
def checkUpdate (L : Lowered) : List String :=
  let r := checkRun L
  (if r.exit == some 0 then [] else ["did not finish"]) ++
    r.of "RowEventsAgree" ++ r.of "FrameAgrees" ++ r.of "StaticValidityIsRefValid"

#guard premisesHold updateUnderRef
#guard realizedThroughout (checkRun updateUnderRef)
#guard agreesIn updateUnderRef (0, 2) fun _ s => s
#eval expectEq "updateUnderRef's rows, stack and trace" (checkUpdate updateUnderRef) []
#guard (match stepAt updateUnderRef (1, 0) with
  | some (m, _, _) => (m.store.get? (Place.binding ([], 0) "x")).isNone &&
      refValid m.trace (.binding ([], 0) "s")
  | none => false)

/-- The first argument comes from a binding initialized earlier in the
same row. The update writes a proper prefix of the place `part` names. -/
def updateAfterInit : Lowered :=
  { prog := [{
      locals := [("x", "Inner", .own), ("part", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [u 1]))), .formRef "part" (at_ "x" [.field 0]),
          .update (B "x") 1 [] []] [1],
        nd [.scopeExit [["x", "part"]]] [2],
        nd [retStatus 0] []] },
    keepInner] }

#guard premisesHold updateAfterInit
#guard realizedThroughout (checkRun updateAfterInit)
#eval expectEq "updateAfterInit's rows, stack and trace" (checkUpdate updateAfterInit) []
#guard (match stepAt updateAfterInit (1, 0) with
  | some (m, _, _) =>
    let r := Root.binding ([], 0) "part"
    (lastBind m.trace r).isSome && !refValid m.trace r
  | none => false)

/-! ## The clause for waiting frames

The clause reads the saved destinations and the references the frames
hold (`waitsHeld`). The caller has no prepared references. Each
place a `writes` entry of the frame above selects, below its entry targets
and its argument temporaries, is a place of the waiting frame's own
activation, is in the state of an object while the waiting frame has a
statement open, or lies under such a place of the waiting frame's own row
(`coverHeld`). It writes only live bindings in that activation (`liveHeld`)
and stays apart from any protected destination (`apartFromDest`). A
structural one, at a type with parts, is covered so by the structural
entries of the waiting frame's row alone and preserves each valid reference,
range base and key set a reference depends on (`protectHeld`).
`stackChecks` checks each pair on accepted runs. The guards below isolate
the first three checks. `OwnershipPayloadWrites.lean` checks which writes the
last is asked of. `OwnershipTesting.lean` exercises the destination and
prepared arguments independently of admission. -/

/- `coverHeld` refuses a store that breaks it: in `delegatePair`, while `g`
runs, `g`'s entry target for `q` rewritten to `main`'s `y`, which `f`'s row
only reads. -/
#guard (match stepAt delegatePair.low (2, 0) with
  | some (m, f, _) =>
    match m.strands.head?, delegatePair.low.prog[1]?, delegatePair.low.prog[2]? with
    | some st, some bf, some bg =>
      (match st.frames with
       | _ :: g :: _ =>
         let covered := fun s =>
           (writeEntryPlaces s bg f.act).all (coverHeld g.act false (writeEntryPlaces s bf g.act))
         covered m.store &&
           !covered (m.store.setRoot (.binding f.act (entryName "q")) (some (.ref (Place.binding ([], 0) "y"))))
       | _ => false)
    | _, _, _ => false
  | none => false)

/- `liveHeld` refuses a state that holds the written binding dead: in
`delegatePair`, while `g` runs, `main`'s state with no binding live, against
`f`, whose row writes `main`'s `x`. -/
#guard (match stepAt delegatePair.low (2, 0) with
  | some (m, _, _) =>
    match m.strands.head?, delegatePair.low.prog[0]?, delegatePair.low.prog[1]? with
    | some st, some bm, some bf =>
      (match st.frames with
       | _ :: f :: main :: _ =>
         (match ((analyzeBody cells (delegatePair.low.pr 0) bm).pass.ins[main.point.2]?).bind id with
          | some a =>
            let ws := writeEntryPlaces m.store bf f.act
            ws.all (liveHeld main.act a.live) && !ws.all (liveHeld main.act [])
          | none => false)
       | _ => false)
    | _, _, _ => false
  | none => false)

/- `protectHeld` refuses a store that breaks it: in `heldAtWrite`, while `f`
runs, its row writes `p^.0`, `main`'s `x.0`, the place `main`'s `r` selects;
with `r` rewritten to select `x.0.0`, a place below it, the write could
replace what `r` names. With `r` rewritten to select `x.1`, the write reaches
only a key set `r` depends on, at `x.0` or below it [PRE-1]. The write is
primitive, so the clause does not ask this of it; the guard reads the
condition by itself. -/
#guard (match stepAt heldAtWrite.low (1, 0) with
  | some (m, f, _) =>
    match m.strands.head?, heldAtWrite.low.prog[0]?, heldAtWrite.low.prog[1]? with
    | some st, some bm, some bf =>
      (match st.frames with
       | _ :: main :: _ =>
         (match ((analyzeBody cells (heldAtWrite.low.pr 0) bm).pass.ins[main.point.2]?).bind id with
          | some a =>
            let below := m.store.setRoot (.binding main.act "r") (some (.ref ⟨.binding main.act "x", [0, 0]⟩))
            let base := (Place.binding main.act "x").below [0]
            let emptyAt := fun (p : Place) => m.store.setRoot (.binding main.act "r") (some (.range p.run []))
            let selectedBy := fun k =>
              m.store.setRoot (.binding main.act "r") (some (.ref ⟨.binding main.act "x", [1]⟩ [k]))
            let protectedAt := fun s =>
              (writeEntryPlaces s bf f.act).all (protectHeld (waitingRefs s a main.act))
            protectedAt m.store && !protectedAt below &&
              !protectedAt (selectedBy base) && !protectedAt (selectedBy (base.below [0])) &&
              protectedAt (selectedBy ((Place.binding main.act "x").below [1])) &&
              !protectedAt (emptyAt base) && !protectedAt (emptyAt (base.below [0])) &&
              protectedAt (emptyAt ((Place.binding main.act "x").below [1]))
          | none => false)
       | _ => false)
    | _, _, _ => false
  | none => false)

/-! ## The types of the places references select

A write through a reference parameter keeps a waiting frame's values of
their types' shapes only where the written place is a part of the type the
writer holds it at, in every value that contains it. `fitsIn` and the clause
on argument temporaries say each selected place holds a value of the
reference's type, which a value of another type may also be. `frameAgrees`
says more (`refsTyped`): each place a frame's reference selects is the part
of the reference's type in the binding it is rooted at, read through that
binding's declared type (`typeUnder`), or is rooted at a named constant. -/

/-- `f(&a)`, whose row reads `p^`, a `Slots<u64>`; `main` also holds `b`, a
`Slots<u8>` with no element. -/
def emptyWindows : Lowered :=
  { prog := [{
      locals := [("a", "Slots<u64>", .own), ("b", "Slots<u8>", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1]))), .init "b" (.leaf (lit (full [])))] [1],
        nd [.call 1 [.ref (B "a")] [] none false] [2],
        nd [.scopeExit [["a", "b"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Slots<u64>", .ref)], row := [rowReads "p"],
      nodes := [
        nd [.read (via "p" [.measure Layout.len])] [1],
        nd [retUnit] []] }] }

/-- `f`'s parameter `p` and its entry target rewritten to `main`'s `b`. -/
def pToB (act : ActId) (s : Store) : Store :=
  ["p", entryName "p"].foldl (fun s x => s.setRoot (.binding act x) (some (.ref (Place.binding ([], 0) "b")))) s

/-- The roots' types of the strand, with `main`'s `b` given `f`'s parameter's
type, `Slots<u64>`. -/
def bAsU64 (frames : List (Frame Pt)) (store : Store) : Root → Option T := fun r =>
  if r == .binding ([], 0) "b" then some "Slots<u64>" else frameTypes emptyWindows frames store r

/- At `f`'s entry, the frame agrees. With `p` and its entry target rewritten
to `main`'s `b`, an empty window, which fits `Slots<u64>` as well as its own
type, the frame does not agree; with `b` given `Slots<u64>` for its type, it
agrees, so the clause on the types of selected places is what refuses it. -/
#guard premisesHold emptyWindows && realizedThroughout (checkRun emptyWindows)
#guard agreesIn emptyWindows (1, 0) fun _ s => s
#guard !agreesIn emptyWindows (1, 0) pToB
#guard agreesWith emptyWindows (1, 0) (valOf []) pToB bAsU64

/- The clause refuses a store with a selected place that is no part of its
root: in `delegatePair`, while `g` runs, `g`'s entry target for `q`
rewritten to a path `main`'s `y` has no part at. -/
#guard (match stepAt delegatePair.low (2, 0), delegatePair.low.prog[2]? with
  | some (m, f, _), some b =>
    match m.strands.head?, ((analyzeBody cells (delegatePair.low.pr 2) b).pass.ins[0]?).bind id with
    | some st, some a =>
      let ty := frameTypes delegatePair.low st.frames
      let broken := m.store.setRoot (.binding f.act (entryName "q")) (some (.ref ⟨.binding ([], 0) "y", [9, 9]⟩))
      refsTyped cells m.store (ty m.store) b f.act a && !refsTyped cells broken (ty m.store) b f.act a
    | _, _ => false
  | _, _ => false)

/-- The frames of a machine that select a place no part of its reference's
type in its root (`refsTyped`), or that do not cover, or keep apart, what
the frame above them may write (`waitsHeld`). -/
def typedWaitChecks (L : Lowered) (m : Machine Pt) : List String :=
  m.strands.flatMap fun st =>
    let typed := st.frames.filterMap fun h =>
      let here := s!"function {h.point.1} node {h.point.2}"
      match L.prog[h.point.1]? with
      | some b =>
        match ((analyzeBody cells (L.pr h.point.1) b).pass.ins[h.point.2]?).bind id with
        | some a => if refsTyped cells m.store (frameTypes L st.frames m.store) b h.act a then none else some s!"typed: {here}"
        | none => some s!"no state: {here}"
      | none => some s!"no body: {here}"
    let waits := (st.frames.zip (st.frames.drop 1)).filterMap fun (above, g) =>
      if waitsHeld cells L.prog L.pr m.store g.point.1 g.point.2 g.act above.point.1 above.act above.dests then none
      else some s!"waits: function {g.point.1} node {g.point.2}"
    typed ++ waits

/-- The findings of a check at each machine of a run of at most `fuel`
steps. -/
def findingsRun (check : Lowered → Machine Pt → List String) (L : Lowered) :
    Nat → Machine Pt → List String → List String
  | 0, _, acc => acc
  | n + 1, m, acc =>
    if m.ended.isSome then acc else
    let acc := acc ++ check L m
    match pick L {} m with
    | some m' => findingsRun check L n m' acc
    | none => acc

/-! ### An atomic update of a whole binding through a reference parameter

`bump(&o)`, whose body is `set r^ = keep(move r^)` [OP-12]. While `keep`
runs, `main`'s `o` holds no value and `bump`'s entry target is `o` itself.
The clause for waiting frames and the one on selected places' types hold at
each machine of the run: the place a reference selects is read for a value
only below its root. The reference `r` remains valid while `keep` runs
and after it returns. -/

/-- `main` calls `bump(&o)`; `bump` updates `r^` through `keep`, which
returns what it was passed. -/
def updateWhole : Lowered :=
  { prog := [{
      locals := [("o", "Inner", .own)],
      nodes := [
        nd [.init "o" (.leaf (lit (strct [u 1])))] [1],
        nd [.call 1 [.ref (B "o")] [B "o"] none false] [2],
        nd [.scopeExit [["o"]]] [3],
        nd [retStatus 0] []] },
    { params := [("r", "Inner", .ref)], row := [rowWrites "r"],
      nodes := [
        nd [.update (via "r") 2 [] []] [1],
        nd [retUnit] []] },
    keepInner] }

#guard premisesHold updateWhole
#guard realizedThroughout (checkRun updateWhole)
#guard agreesIn updateWhole (1, 0) fun _ s => s
#eval expectEq "updateWhole's rows, stack and trace" (checkUpdate updateWhole) []
#eval expectEq "updateWhole's machines the clauses on waiting frames and selected places' types refuse"
  (findingsRun typedWaitChecks updateWhole 400 (Machine.start updateWhole) []) ([] : List String)
#guard (match stepAt updateWhole (2, 0) with
  | some (m, _, _) =>
    match m.strands.head? with
    | some st =>
      (match st.frames with
       | _ :: bump :: _ =>
         heldTargets m.store (.binding bump.act (entryName "r")) == [Place.binding ([], 0) "o"] &&
           (m.store.get? (Place.binding ([], 0) "o")).isNone
       | _ => false)
    | none => false
  | none => false)

/-! ### A reference to a named constant

`f(&C)` passes a reference to the named constant `C` [REF-1], and `f`'s row
reads `p^`. This code gives `C` no value (`Code.consts`), so the machine's
start binds none there (`Machine.start`) and the place `p` was passed holds no
value: `f`'s frame does not agree at its entry (`fitsIn`), and its read is not
defined, which realizes its node. The statements take the store the execution
starts with to hold every named constant, of its type (`constantsHeld`,
through `Reached`), which this start does not; the program meets every other
premise. In a store that holds a `Pair` at `C`, the frame agrees: the clause
on selected places' types asks nothing of a constant's place. Code that gives
`C` a `Pair` meets every premise (`constRefHeld`, below). -/

/-- `main` calls `f(&C)`; `f` reads `p^.0`. -/
def constRef : Lowered :=
  { prog := [{
      consts := [("C", "Pair")],
      nodes := [
        nd [.call 1 [.ref ⟨.constant "C", []⟩] [] none false] [1],
        nd [retStatus 0] []] },
    { params := [("p", "Pair", .ref)], locals := [("v", "u64", .own)], row := [rowReads "p"],
      nodes := [
        nd [.init "v" (.leaf (bare (via "p" [.field 0])))] [1],
        nd [.scopeExit [["v"]]] [2],
        nd [retUnit] []] }] }

/-- The store with `C` holding a `Pair`. -/
def withC (_ : ActId) (s : Store) : Store := s.setRoot (.constant "C") (some (.owned (strct [u 1, u 2])))

#guard missesOnly constRef ["constantsHeld"]
#guard realizedThroughout (checkRun constRef)
#guard (checkRun constRef).stuck constRef
#eval expectEq "constRef's frames that do not agree" (((checkRun constRef).of "FrameAgrees").take 1)
  ["function 1 node 0"]
#guard !agreesIn constRef (1, 0) fun _ s => s
#guard agreesIn constRef (1, 0) withC

/-- `main` binds `r = &C` and reads `r^.0`. The formation is typed
(`callsTyped`) and its step realizes its node; this code gives `C` no value,
so the place `r` selects holds none and `main`'s frame does not agree after
it (`heldFits`). The constants premise is false of the code, as of
`constRef`'s, and in a store that holds a `Pair` at `C` the frame agrees. -/
def constLocal : Lowered :=
  { prog := [{
      consts := [("C", "Pair")],
      locals := [("r", "Pair", .ref), ("v", "u64", .own)],
      nodes := [
        nd [.formRef "r" ⟨.constant "C", []⟩] [1],
        nd [.init "v" (.leaf (bare (via "r" [.field 0])))] [2],
        nd [.scopeExit [["v", "r"]]] [3],
        nd [retStatus 0] []] }] }

#guard missesOnly constLocal ["constantsHeld"]
#guard realizedThroughout (checkRun constLocal)
#guard (checkRun constLocal).stuck constLocal
#eval expectEq "constLocal's frames that do not agree" (((checkRun constLocal).of "FrameAgrees").take 1)
  ["function 0 node 1"]
#guard !agreesIn constLocal (0, 1) fun _ s => s
#guard agreesIn constLocal (0, 1) withC

/-! ### Two parameters with the same binding name

The arguments fit their respective parameters. At entry `Body.decl?`
reads the first declaration of `x`, while `bindArgs` writes the second
value last. The two declarations compete in one scope [TYPE-6]. -/

def repeatedParam : Lowered :=
  { prog := [{
      nodes := [
        nd [.call 1 [.own (lit (strct [u 1, u 2])), .own (lit (u 3))] [] none false] [1],
        nd [retStatus 0] []] },
    { params := [("x", "Pair", .own), ("x", "u64", .own)],
      nodes := [nd [.scopeExit [["x"]]] [1], nd [retUnit] []] }] }

#guard realizedThroughout (checkRun repeatedParam)
#eval expectEq "repeatedParam's first frame disagreement"
  (((checkRun repeatedParam).of "FrameAgrees").take 1) ["function 1 node 0"]
#eval expectEq "repeatedParam's missing premises" (premisesMissed repeatedParam) ["namesFormed"]
#guard judgedPremisesHold repeatedParam

/-! ### Passing a range through a loop summary

The loop gives `cur` two possible ranges. The loop head describes it by
one path of its static shape with opaque captured offsets, not by a cover
(`Holder.atHeader`, fedce8e93, #1149). The changed calls alter both
the parameter and its entry binding. Each slot lies under the summary
but the list differs from the argument's selection. -/

def passCoveredRange : Lowered :=
  { prog := [{
      locals := [("values", "Array<u8>", .own), ("more", "bool", .own), ("cur", "Range<u8>", .ref)],
      nodes := [
        nd [.init "values" (.leaf (lit (full [.int 8 false 0, .int 8 false 0, .int 8 false 0,
          .int 8 false 0])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRange "cur" (B "values") 0 4] [3],
        nd [.branch (B "more")] [4, 7],
        nd [.call 1 [.ref (via "cur")] [] none false] [5],
        nd [.formRange "cur" (B "values") 1 3] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["values", "more", "cur"]]] [8],
        nd [retStatus 0] []] },
    { params := [("p", "Range<u8>", .ref)], nodes := [nd [retUnit] []] }],
    facts := [(0, .le 0 4), (0, .leLen 4 (B "values")), (0, .le 1 3), (0, .leLen 3 (B "values"))] }

def changeRangeSlots (change : List Place → List Place) : Lowered :=
  { passCoveredRange with
    patch := [((0, 4), patchRow (fun _ v => v) fun c =>
      match c with
      | .call e args d r =>
        .call e (args.map fun (n, h) =>
          match h with
          | .range b es => (n, .range b (change es))
          | _ => (n, h)) d r
      | _ => c)] }

def repeatedRangeSlot : Lowered := changeRangeSlots fun
  | p :: _ :: rest => p :: p :: rest
  | es => es

/-- Even a permutation with no duplicates changes what the callee indexes. -/
def reversedRangeSlots : Lowered := changeRangeSlots List.reverse

/-- Whether `x` is invalid on entry to node `j`, and each of its locations as
a path or a cover. -/
def locationKinds (L : Lowered) (fn j : Nat) (x : String) : Option (Bool × List String) :=
  match L.prog[fn]? with
  | some b =>
    match ((analyzeBody cells (L.pr fn) b).pass.ins[j]?).bind id with
    | some a => (a.holders.find? (·.name == x)).map fun h =>
        (h.invalid.isSome, h.targets.map fun | .cover .. => "cover" | .path _ => "path")
    | none => none
  | none => none

#guard premisesHold passCoveredRange
#eval expectEq "cur on entry to the loop's call" (locationKinds passCoveredRange 0 4 "cur")
  (some (false, ["path"]))
#guard realizedThroughout (checkRun passCoveredRange)
#guard ((checkRun passCoveredRange).of "FrameAgrees").isEmpty
#guard premisesHold repeatedRangeSlot
#eval expectEq "repeatedRangeSlot's first frame disagreement"
  (((checkRun repeatedRangeSlot).of "FrameAgrees").take 1) ["function 1 node 0"]
#eval expectEq "repeatedRangeSlot's first unrealized step" (firstUnrealized repeatedRangeSlot)
  (some "function 0 node 4: what it leaves")
#guard premisesHold reversedRangeSlots
#eval expectEq "reversedRangeSlots' first unrealized step" (firstUnrealized reversedRangeSlots)
  (some "function 0 node 4: what it leaves")

/-- The call reads the new binding of `r`, made earlier in this same node. -/
def rebindThenPass : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own), ("y", "u64", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1))), .init "y" (.leaf (lit (u 2)))] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.formRef "r" (B "y"), .call 1 [.ref (via "r")] [] none false] [3],
        nd [.scopeExit [["x", "y", "r"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowReads "p"],
      nodes := [nd [.read (via "p")] [1], nd [retUnit] []] }] }

#guard premisesHold rebindThenPass
#guard realizedThroughout (checkRun rebindThenPass)
#guard ((checkRun rebindThenPass).of "FrameAgrees").isEmpty
#guard (match stepAt rebindThenPass (1, 0) with
  | some (m, f, _) => heldTargets m.store (.binding f.act "p") == [Place.binding ([], 0) "y"]
  | none => false)

/-! ### The referent step of a reference argument [TYPE-7, REF-1]

The callee leaves its parameter unused. A field of the pair is a
place, while the binding that holds a reference to the pair has no
fields. The two paths have the same result from `Body.placeTy`. -/

def pairFieldArg (p : RPlace T) : Lowered :=
  { prog := [{
      locals := [("x", "Pair", .own), ("r", "Pair", .ref)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.formRef "r" (B "x")] [2],
        nd [.call 1 [.ref p] [] none false] [3],
        nd [.scopeExit [["x", "r"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], nodes := [nd [retUnit] []] }] }

def throughPairArg : Lowered := pairFieldArg (via "r" [.field 0])
def missingDerefArg : Lowered := pairFieldArg (at_ "r" [.field 0])

def pointsToField (L : Lowered) (x : String) (present : Bool) : Bool :=
  match stepAt L (1, 0) with
  | some (m, f, _) =>
    let q := (Place.binding ([], 0) x).below [0]
    heldTargets m.store (.binding f.act "p") == [q] && m.store.placeExists q == present
  | none => false

#guard premisesHold throughPairArg && realizedThroughout (checkRun throughPairArg)
#guard pointsToField throughPairArg "x" true
#guard ((checkRun throughPairArg).of "FrameAgrees").isEmpty && (checkRun throughPairArg).exit == some 0
/- Node formation refuses a projection through a reference binding that does
not start at its referent (`Ev.projectionsFormed`, 2c3913127), and main's
check of the argument's fresh selection (`rowSources`) refuses the call's step. -/
#eval expectEq "missingDerefArg's unformed nodes and unrealized steps"
  (judgedPremisesHold missingDerefArg, unformedNodes missingDerefArg,
    (checkRun missingDerefArg).of "realizes")
  (false, [(0, 2)], ["function 0 node 2: what it forms"])
#guard pointsToField missingDerefArg "r" false
#eval expectEq "missingDerefArg's first frame disagreement"
  ((checkRun missingDerefArg).of "FrameAgrees").head? (some "function 1 node 0")
#eval expectEq "missingDerefArg's missing premises" (premisesMissed missingDerefArg) ["callsTyped"]

/-- A referent step on an owned binding also changes the liveness
judgment. `ownRoot` ignores paths with that step, even when the binding
has never held a value. No access in the callee can expose the error. -/
def deadPairArg (steps : List (StepR T)) : Lowered :=
  { prog := [{
      locals := [("x", "Pair", .own)],
      nodes := [nd [.call 1 [.ref (at_ "x" steps)] [] none false] [1], nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], nodes := [nd [retUnit] []] }] }

def extraDerefArg : Lowered := deadPairArg [.deref, .field 0]
def lateDerefArg : Lowered := deadPairArg [.field 0, .deref]

/- Main's argument check reads only resolved locations (`argLocHolds` in
`callArgsMatch`, 52e46fe07), so neither call's step leaves what its node
gives. -/

#guard !accepted cells (deadPairArg [.field 0]).pr (deadPairArg [.field 0]).prog
#guard judgedPremisesHold extraDerefArg
#eval expectEq "extraDerefArg's unrealized steps" ((checkRun extraDerefArg).of "realizes")
  ["function 0 node 0: what it leaves"]
#guard pointsToField extraDerefArg "x" false
#eval expectEq "extraDerefArg's first frame disagreement"
  ((checkRun extraDerefArg).of "FrameAgrees").head? (some "function 1 node 0")
#eval expectEq "extraDerefArg's missing premises" (premisesMissed extraDerefArg) ["callsTyped"]
#guard judgedPremisesHold lateDerefArg
#eval expectEq "lateDerefArg's unrealized steps" ((checkRun lateDerefArg).of "realizes")
  ["function 0 node 0: what it leaves"]
#guard pointsToField lateDerefArg "x" false
#eval expectEq "lateDerefArg's first frame disagreement"
  ((checkRun lateDerefArg).of "FrameAgrees").head? (some "function 1 node 0")
#eval expectEq "lateDerefArg's missing premises" (premisesMissed lateDerefArg) ["callsTyped"]

/-- Test the argument representation directly. Forwarding a reference
uses the current binding (`via`), even if the parameter was rebound.
`refParam` names its saved entry target in a resolved location and
`resolveRow` never lowers it as a written argument. -/
def wordReferenceArgument (p : RPlace T) : Bool :=
  argsTyped cells { params := [("r", "u64", .ref)], consts := [("C", "u64")] }
    { params := [("p", "u64", .ref)] } [.ref p] 0

#guard wordReferenceArgument (via "r")
#guard !wordReferenceArgument (B "r")
#guard !wordReferenceArgument (via "r" [.deref])
#guard !wordReferenceArgument ⟨.refParam "r", []⟩
#guard wordReferenceArgument ⟨.constant "C", []⟩
#guard !wordReferenceArgument ⟨.constant "C", [.deref]⟩

/-! ### An argument selecting a field after an enum changes variant

At node 1 the variant fact holds when the node begins. Moving the old
value out and assigning a new one changes what field 0 means before
the call selects it [REF-1]. Both variants have a field at that path. -/

def replaceThenPassPayload (replacement : Owned) : Lowered :=
  { prog := [{
      locals := [("e", "Either", .own), ("old", "Either", .own)],
      nodes := [
        nd [.init "e" (.leaf (lit eitherWindow))] [1],
        nd [.init "old" (.leaf (mv (B "e"))),
            .assign (B "e") (.leaf (lit replacement)),
            .call 1 [.ref (at_ "e" [.payload 0 0])] [] none false] [2],
        nd [.scopeExit [["e", "old"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Slots<u8>", .ref)], nodes := [nd [retUnit] []] }],
    facts := [(0, .variant (B "e") 0)] }

def windowAtCall (L : Lowered) : Bool :=
  match stepAt L (0, 1) with
  | some (_, f, .ok store _ (.call ..)) =>
    (Query.variant (B "e") 0).holds cells (valOf [] f.act) store f.act
  | _ => false

#guard premisesHold (replaceThenPassPayload eitherWindow)
#guard factsHoldAt (replaceThenPassPayload eitherWindow) (· == 1)
#guard windowAtCall (replaceThenPassPayload eitherWindow)
#guard pointsToField (replaceThenPassPayload eitherWindow) "e" true
#guard realizedThroughout (checkRun (replaceThenPassPayload eitherWindow))
#guard ((checkRun (replaceThenPassPayload eitherWindow)).of "FrameAgrees").isEmpty
#guard (checkRun (replaceThenPassPayload eitherWindow)).exit == some 0

#guard premisesHold (replaceThenPassPayload eitherWord)
#guard factsHoldAt (replaceThenPassPayload eitherWord) (· == 1)
#guard !windowAtCall (replaceThenPassPayload eitherWord)
#guard pointsToField (replaceThenPassPayload eitherWord) "e" true
#guard paramMisfitAt (replaceThenPassPayload eitherWord) (1, 0) "p" "Slots<u8>"
#eval expectEq "changed variant's first frame disagreement"
  ((checkRun (replaceThenPassPayload eitherWord)).of "FrameAgrees").head? (some "function 1 node 0")
#eval expectEq "changed variant's first unrealized step" (firstUnrealized (replaceThenPassPayload eitherWord))
  (some "function 0 node 1: what it leaves")

/-- A field list alone does not identify a struct in the abstract cells
[TYPE-2]. Each modified cell still gives Pair its two declared fields,
but permits a value that has no word there. -/
def firstFieldTyped (tc : TypeCells T) : Bool :=
  argsTyped tc { locals := [("x", "Pair", .own)] } { params := [("p", "u64", .ref)] }
    [.ref (at_ "x" [.field 0])] 0

def scalarWithFields : TypeCells T :=
  { cells with
    primitive := fun t => t == "Pair" || cells.primitive t
    scalar := fun t => cells.scalar (if t == "Pair" then "u64" else t) }
def handleWithFields : TypeCells T := { cells with handle := fun t => t == "Pair" || cells.handle t }
def enumWithFields : TypeCells T :=
  { cells with variants := fun t => if t == "Pair" then [[]] else cells.variants t }

#guard firstFieldTyped cells
#guard fitsTy scalarWithFields "Pair" (u 1)
#guard fitsTy handleWithFields "Pair" (.handle ([], 0))
#guard fitsTy enumWithFields "Pair" (.agg false 0 .nil)
#guard !firstFieldTyped scalarWithFields
#guard !firstFieldTyped handleWithFields
#guard !firstFieldTyped enumWithFields

/-- The ring holds a word at its length even when both the field and
variant cells list a pair there [TYPE-12, MSR-1]. The descriptor word
has no typed reference position in the frame model. -/
def storageWithFields : TypeCells T :=
  { cells with
    fields := fun t => if t == "Ring<u64>" then ["Pair"] else cells.fields t
    variants := fun t => if t == "Ring<u64>" then [["Pair"]] else cells.variants t }

def pairProjectionTyped (tc : TypeCells T) (s : StepR T) : Bool :=
  argsTyped tc { locals := [("w", "Ring<u64>", .own)] } { params := [("p", "Pair", .ref)] }
    [.ref (at_ "w" [s])] 0

#guard fitsTy storageWithFields "Ring<u64>" ringHeadOne
example : ringHeadOne.at? [Layout.len] = some (u 1) := rfl
#eval expectEq "typed position of the ring's length"
  (typeAtPath storageWithFields "Ring<u64>" ringHeadOne [0]) none
#guard !pairProjectionTyped { storageWithFields with variants := cells.variants } (.field 0)
#guard !pairProjectionTyped { storageWithFields with fields := cells.fields } (.payload 0 0)

/-! ### Passing a ring element with a subscript of a different storage type

Both calls pass index 0 below length 1. Only the ring's slot map accounts
for the head at slot 1 [WIN-1]. The callee reads the selected element. -/

def readArgument (ty : T) (value : Owned) (steps : List (StepR T)) : Lowered :=
  { prog := [{
      locals := [("w", ty, .own)],
      nodes := [
        nd [.init "w" (.leaf (lit value))] [1],
        nd [.call 1 [.ref (at_ "w" steps)] [] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowReads "p"],
      nodes := [nd [.read (via "p")] [1], nd [retUnit] []] }] }

def ringArg (storageTy : T) : Lowered :=
  readArgument "Ring<u64>" ringHeadOne [.index storageTy 0]

/-- Check the parameter's actual target on entry and whether it holds a value. -/
def argSlotAt (L : Lowered) (slot : Nat) (full : Bool) : Bool :=
  match stepAt L (1, 0) with
  | some (m, f, _) =>
    let q := (Place.binding ([], 0) "w").below [Layout.slots, slot]
    heldTargets m.store (.binding f.act "p") == [q] && m.store.holds q == full
  | none => false

#guard premisesHold (ringArg "Ring<u64>")
#guard argSlotAt (ringArg "Ring<u64>") 1 true
#guard realizedThroughout (checkRun (ringArg "Ring<u64>"))
#guard ((checkRun (ringArg "Ring<u64>")).of "FrameAgrees").isEmpty
#guard (checkRun (ringArg "Ring<u64>")).exit == some 0

#guard judgedPremisesHold (ringArg "Slots<u64>")
#guard argSlotAt (ringArg "Slots<u64>") 0 false
/- Main checks each reference argument's fresh selection against its
parameter's type where the call forms it (`rowSources`, `argumentSources`,
4e875a83a), so the call's step does not realize its node. -/
#eval expectEq "ringArg's unrealized steps" ((checkRun (ringArg "Slots<u64>")).of "realizes")
  ["function 0 node 1: what it forms"]
#guard (checkRun (ringArg "Slots<u64>")).stuck (ringArg "Slots<u64>")
#eval expectEq "ringArg's frame disagreement" ((checkRun (ringArg "Slots<u64>")).of "FrameAgrees")
  ["function 1 node 0"]
#eval expectEq "ringArg's missing premises" (premisesMissed (ringArg "Slots<u64>")) ["callsTyped"]

/-- Offset zero of the selected range is slot one of the array. The
offset step reads no descriptor and needs no storage type. -/
def rangeOffsetArg : Lowered :=
  { readArgument "Array<u64>" (full [u 3, u 5]) [.range "Array<u64>" 1 2, .index "Slots<u64>" 0] with
    facts := [(0, .le 1 2), (0, .leLen 2 (B "w"))] }

#guard premisesHold rangeOffsetArg
#guard argSlotAt rangeOffsetArg 1 true
#guard realizedThroughout (checkRun rangeOffsetArg)
#guard ((checkRun rangeOffsetArg).of "FrameAgrees").isEmpty
#guard (checkRun rangeOffsetArg).exit == some 0

/-! ### Storage selections under abstract subscript and element cells

An injective slot map can send a logical offset outside the allocation.
Independently, a type with a range kind can have three word fields
and no element type. Exercise the machine's call and the callee's
entry with the same cells as the caller's shape and argument checks. -/

def selectionCells (shift : Nat) (words : Bool) : TypeCells T :=
  { cells with
    subscript := fun _ => { injective := true, reads := false, slot := fun _ _ i => i + shift }
    fields := fun t => if words && t == "Array<u64>" then ["u64", "u64", "u64"] else cells.fields t
    elem := fun t => if words && t == "Array<u64>" then none else cells.elem t
    handle := fun _ => false
    keySet := fun _ => false
    segmented := fun _ => false }

private theorem selectionCellsLawful (words : Bool) : LawfulCells (selectionCells 0 words) := by
  refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · intro t _ h c n _ i k _ _ he
    exact he
  · intro t _ h c
    exact ⟨fun _ hi => hi, fun _ _ _ _ he => he⟩
  · intro t h
    cases h

example : ¬ LawfulCells (selectionCells 1 false) := by
  intro h
  have bad := h.slot_lt "Array<u64>" (by decide) 0 1 0 (by decide)
  exact (by decide : ¬ ((selectionCells 1 false).subscript "Array<u64>").slot 0 1 0 < 1) bad

def selectionRealizes (tc : TypeCells T) (L : Lowered) (j : Nat) (fn : Nat := 0) : Bool :=
  match stepAt L (fn, j) with
  | some (m, f, .ok store evs ctl) =>
    stepRealizes tc (valOf [] f.act) L.prog { node := fun p => some p } L.pr fn j m.store f.act (stepStoreBefore L m)
      ((rootFrame m).map (·.1.frames) |>.getD []) (.ok store evs ctl)
  | _ => false

def selectionAgrees (tc : TypeCells T) (L : Lowered) (pt : Pt) : Bool :=
  agreesWith L pt (valOf []) (fun _ s => s) (frameTypes L) tc

/-- Both copies of the argument use the slot map of the chosen cells.
The caller writes a length and capacity of one. -/
def shiftedIndexArg : Lowered :=
  { readArgument "Array<u64>" (storage 1 1 0 [none]) [.index "Array<u64>" 0] with
    patch := [((0, 1), patchRow (fun _ v => v) fun
      | .call e args d r => .call e (args.map fun (x, v) =>
        match v with
        | .ref q => (x, .ref ⟨q.root, [Layout.slots, 1]⟩)
        | _ => (x, v)) d r
      | ctl => ctl)] }

def plainIndexArg : Lowered := readArgument "Array<u64>" (full [u 7]) [.index "Array<u64>" 0]

#guard selectionRealizes (selectionCells 0 false) plainIndexArg 0
#guard selectionRealizes (selectionCells 0 false) plainIndexArg 1
#guard argSlotAt plainIndexArg 0 true
#guard selectionAgrees (selectionCells 0 false) plainIndexArg (1, 0)
#guard callsTyped (selectionCells 1 false) shiftedIndexArg.prog
#guard accepted (selectionCells 1 false) shiftedIndexArg.pr shiftedIndexArg.prog
#guard argSlotAt shiftedIndexArg 1 false
#guard (checkRun shiftedIndexArg).stuck shiftedIndexArg
#guard !selectionAgrees (selectionCells 1 false) shiftedIndexArg (1, 0)
-- Only the capacity law rules out this map. Occupancy checks the
-- allocated slot 0, and both copies of the reference select slot 1.
#guard windowShaped (selectionCells 1 false) "Array<u64>" (storage 1 1 0 [none])
#guard selectionRealizes (selectionCells 1 false) shiftedIndexArg 0
#guard selectionRealizes (selectionCells 1 false) shiftedIndexArg 1

/-- Without an element cell the three fields suffice for descriptor
reads and an empty selection. Even an empty range needs an element
type at the parameter (`bindingTyped`, `selFitsExcept`). -/
def emptySliceArg (value : Owned) : Lowered :=
  { prog := [{
      locals := [("w", "Array<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit value))] [1],
        nd [.call 1 [.ref (at_ "w" [.range "Array<u64>" 0 0])] [] none false] [2],
        nd [.scopeExit [["w"]]] [3], nd [retStatus 0] []] },
    { params := [("p", "Array<u64>", .ref)], nodes := [nd [retUnit] []] }],
    facts := [(0, .le 0 0), (0, .leLen 0 (B "w"))] }

def wordsSliceArg : Lowered := emptySliceArg (strct [u 0, u 0, u 0])
def arraySliceArg : Lowered := emptySliceArg (full [])

#guard callsTyped (selectionCells 0 false) arraySliceArg.prog
#guard selectionRealizes (selectionCells 0 false) arraySliceArg 1
#guard selectionAgrees (selectionCells 0 false) arraySliceArg (1, 0)
#guard accepted (selectionCells 0 true) wordsSliceArg.pr wordsSliceArg.prog
#guard selectionRealizes (selectionCells 0 true) wordsSliceArg 0
#guard !selectionRealizes (selectionCells 0 true) wordsSliceArg 1
-- The row succeeds. The parameter cannot take the range, even empty.
#guard match stepAt wordsSliceArg (0, 1), nodeAt? (selectionCells 0 true) wordsSliceArg.prog wordsSliceArg.pr 0 1 with
  | some (m, f, .ok store evs (.call entry args dest resume)), some (c, a, node) =>
    let ctl := Control.call entry args dest resume
    let val := valOf [] f.act
    let before := stepStoreBefore wordsSliceArg m
    stepActs c 0 wordsSliceArg.prog { node := fun p => some p } ((rootFrame m).map (·.1.frames) |>.getD []) val m.store f.act before a node
        store evs ctl &&
      !callArgsMatch c wordsSliceArg.prog val store f.act a node.evs evs ctl &&
      !stepLeaves c wordsSliceArg.prog val m.store f.act before a node store evs ctl
  | _, _ => false
#guard selectionAgrees (selectionCells 0 true) wordsSliceArg (0, 1)
#guard match stepAt wordsSliceArg (1, 0) with
  | some (m, f, _) =>
    match m.store.root? (.binding f.act "p") with
    | some (.range b []) => b == Place.binding oneAct "w" &&
        !bindingTyped (selectionCells 0 true) m.store (fun _ => some "Array<u64>") f.act "Array<u64>" "p"
    | _ => false
  | _ => false
#guard !selectionAgrees (selectionCells 0 true) wordsSliceArg (1, 0)
#guard !callsTyped (selectionCells 0 true) wordsSliceArg.prog

/-! ### A reference argument that names a measure

A ring's length is a word. Its slots are no measure, and a word has no
length field [MSR-1]. All three calls use the same read-only parameter. -/

def ringLenArg : Lowered := readArgument "Ring<u64>" ringHeadOne [.measure Layout.len]
def ringSlotsArg : Lowered := readArgument "Ring<u64>" ringHeadOne [.measure Layout.slots]
def wordLenArg : Lowered := readArgument "u64" (u 1) [.measure Layout.len]

/-- With no effect on the parameter, the callee's row has no entry
target to check in `fitsAfter`. Its holder must still agree on entry. -/
def unusedSlotsArg : Lowered :=
  { ringSlotsArg with
    prog := ringSlotsArg.prog.set 1
      { params := [("p", "u64", .ref)], nodes := [nd [retUnit] []] } }

/- The length passes call typing, and the callee may read it through its
parameter. Main's check of each reference argument's fresh selection against its parameter's
type where the call forms it (`rowSources`, `argumentSources`, 4e875a83a)
takes the word (`RowEdit.selectionPlaced`), and refuses the call's step in
each program below. -/
#guard judgedPremisesHold ringLenArg
#eval expectEq "ringLenArg's missing premises" (premisesMissed ringLenArg) []
#eval expectEq "ringLenArg's unrealized steps" ((checkRun ringLenArg).of "realizes")
  ([] : List String)
#eval expectEq "ringLenArg's frame disagreements" ((checkRun ringLenArg).of "FrameAgrees")
  ([] : List String)
#eval expectEq "ringLenArg's exit" (checkRun ringLenArg).exit (some 0)

/-- Even matching the parameter type to the word cell cannot give a
descriptor integer the shape of a pair. Test the typing premise alone
with the same ring and argument, changing the abstract word type. -/
def lengthArgumentTyped (tc : TypeCells T) : Bool :=
  argsTyped tc { locals := [("w", "Ring<u64>", .own)] }
    { params := [("p", tc.word, .ref)] } [.ref (at_ "w" [.measure Layout.len])] 0

#guard lengthArgumentTyped cells
#guard !fitsTy cells "Pair" (u 1)
#guard !lengthArgumentTyped { cells with word := "Pair" }

/-- The abstract cells can give a type both an element and a scalar
or handle classification. In either case a value without a descriptor
fits the base type. Such a type cannot justify a length argument. -/
def scalarBaseCells : TypeCells T :=
  { cells with
    primitive := fun t => t == "Ring<u64>" || cells.primitive t
    scalar := fun t => cells.scalar (if t == "Ring<u64>" then "u64" else t) }
def handleBaseCells : TypeCells T :=
  { cells with handle := fun t => t == "Ring<u64>" || cells.handle t }

#guard fitsTy scalarBaseCells "Ring<u64>" (u 1)
#guard fitsTy handleBaseCells "Ring<u64>" (.handle ([], 0))
#guard !lengthArgumentTyped scalarBaseCells
#guard !lengthArgumentTyped handleBaseCells
#guard !lengthArgumentTyped { cells with elem := fun _ => none }

#guard judgedPremisesHold ringSlotsArg
#guard paramMisfitAt ringSlotsArg (1, 0) "p" "u64"
#eval expectEq "ringSlotsArg's first unrealized step" (firstUnrealized ringSlotsArg)
  (some "function 0 node 1: what it forms")
#eval expectEq "ringSlotsArg's first frame disagreement"
  (((checkRun ringSlotsArg).of "FrameAgrees").take 1) ["function 1 node 0"]
#eval expectEq "ringSlotsArg's missing premises" (premisesMissed ringSlotsArg) ["callsTyped"]

#guard judgedPremisesHold unusedSlotsArg
#eval expectEq "unusedSlotsArg's unrealized steps" ((checkRun unusedSlotsArg).of "realizes")
  ["function 0 node 1: what it forms"]
#guard paramMisfitAt unusedSlotsArg (1, 0) "p" "u64"
#eval expectEq "unusedSlotsArg's first frame disagreement"
  (((checkRun unusedSlotsArg).of "FrameAgrees").take 1) ["function 1 node 0"]
#eval expectEq "unusedSlotsArg's missing premises" (premisesMissed unusedSlotsArg) ["callsTyped"]

#guard judgedPremisesHold wordLenArg
#eval expectEq "wordLenArg's unrealized steps" ((checkRun wordLenArg).of "realizes")
  ["function 0 node 1: what it forms"]
#guard (checkRun wordLenArg).stuck wordLenArg
#eval expectEq "wordLenArg's first frame disagreement"
  (((checkRun wordLenArg).of "FrameAgrees").take 1) ["function 1 node 0"]
#eval expectEq "wordLenArg's missing premises" (premisesMissed wordLenArg) ["callsTyped"]

/-! ### An index below a loop summary

The two fields of `top` have length one. The summary for `cur` has
anchor `top`, so the index in the call's argument is outside the
known prefix checked by `Loc.boundedAt`. The callee reads the element. -/

def coveredIndexArg (i : Sym) : Lowered :=
  let w := storage 1 2 0 [some (strct [u 3, u 5]), none]
  { prog := [{
      locals := [("top", "Top", .own), ("more", "bool", .own), ("cur", "Slots<E>", .ref)],
      nodes := [
        nd [.init "top" (.leaf (lit (strct [w, w])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "cur" (at_ "top" [.field 0])] [3],
        nd [.branch (B "more")] [4, 7],
        nd [.call 1 [.ref (via "cur" [.index "Slots<E>" i])] [] none false] [5],
        nd [.formRef "cur" (at_ "top" [.field 1])] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["top", "more", "cur"]]] [8],
        nd [retStatus 0] []] },
    { params := [("p", "E", .ref)], row := [rowReads "p"],
      nodes := [nd [.read (via "p")] [1], nd [retUnit] []] }] }

#guard premisesHold (coveredIndexArg 0) && coveredAt (coveredIndexArg 0) 0 4 "cur"
#guard realizedThroughout (checkRun (coveredIndexArg 0))
#guard ((checkRun (coveredIndexArg 0)).of "FrameAgrees").isEmpty
#guard (checkRun (coveredIndexArg 0)).exit == some 0
#guard premisesHold (coveredIndexArg 1) && coveredAt (coveredIndexArg 1) 0 4 "cur"
#guard (checkRun (coveredIndexArg 1)).stuck (coveredIndexArg 1)
#eval expectEq "coveredIndexArg 1's first frame disagreement"
  (((checkRun (coveredIndexArg 1)).of "FrameAgrees").take 1) ["function 1 node 0"]
#eval expectEq "coveredIndexArg 1's first unrealized step" (firstUnrealized (coveredIndexArg 1))
  (some "function 0 node 4: what it leaves")

/-! ### The saved destination of a copying update [OP-12]

The loop can select either field of the pair. On its first iteration
the call reads field zero and returns that word. Only the saved
destination changes in the second run. The cover includes the whole
pair, but replacing it with the word loses the other field. -/

def coveredUpdate : Lowered :=
  { prog := [{
      locals := [("x", "Pair", .own), ("more", "bool", .own), ("cur", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [u 3, u 5])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "cur" (at_ "x" [.field 0])] [3],
        nd [.branch (B "more")] [4, 7],
        nd [.update (via "cur") 1 [] []] [5],
        nd [.formRef "cur" (at_ "x" [.field 1])] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["x", "more", "cur"]]] [8],
        nd [retStatus 0] []] },
    { params := [("v", "u64", .own)], result := some "u64",
      nodes := [nd [.ret (some (.leaf (bare (B "v")))) none] []] }] }

def redirectedUpdate : Lowered :=
  { coveredUpdate with
    patch := [((0, 4), patchRow (fun _ v => v) fun
      | .call e args [q] r => .call e args [⟨q.root, []⟩] r
      | ctl => ctl)] }

/-- Check the read and the saved destination separately, including
the waiting stack just before the callee returns. -/
def updateReturnAt (L : Lowered) (path : List Nat) : Bool :=
  let x := Place.binding oneAct "x"
  match stepAt L (0, 4), stepAt L (1, 0) with
  | some (_, _, .ok _ evs (.call _ _ [d] _)), some (m, f, .ok _ _ (.ret [v])) =>
    d == x.below path && f.dests == [d] && natOf (.owned v) == 3 &&
      ((RowEvent.accesses evs).any fun a => a.kind == .read && a.place == x.below [0]) &&
      (match rootFrame m with
       | some (st, _) => (stackChecks L [] m st.frames st.frames [] [] none).isEmpty
       | none => false)
  | _, _ => false

#guard premisesHold coveredUpdate && coveredAt coveredUpdate 0 4 "cur"
#guard updateReturnAt coveredUpdate [0]
#guard realizedThroughout (checkRun coveredUpdate)
#eval expectEq "covered field update's rows, stack and trace" (checkUpdate coveredUpdate) []
#guard premisesHold redirectedUpdate && coveredAt redirectedUpdate 0 4 "cur"
#guard updateReturnAt redirectedUpdate []
#guard match stepAt redirectedUpdate (0, 5) with
  | some (m, f, _) =>
    (m.store.root? (.binding f.act "x")).any fun v => natOf v == 3
  | _ => false
#eval expectEq "redirected update's first frame disagreement"
  ((checkRun redirectedUpdate).of "FrameAgrees").head? (some "function 0 node 5")
#guard !selectionRealizes cells redirectedUpdate 4

/-! ### A copying update of a field over a storage descriptor [OP-12, TYPE-12]

The same field list can coexist with an element cell. Both executions
save the exact field they read. Only the second value has a length
at that field, which must equal its capacity. A freshly written field
step needs a parent type without an element cell (`RowEdit.parentFits`,
4e875a83a), so the second update's read is not held at the place it
writes (`accessHeld`) and its step is not realized. -/

def pairStorageCells : TypeCells T :=
  { selectionCells 0 false with
    elem := fun t => if t == "Pair" then some "u64" else (selectionCells 0 false).elem t }

example : LawfulCells pairStorageCells := by
  refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · intro t _ h c n _ i k _ _ he
    exact he
  · intro t _ h c
    exact ⟨fun _ hi => hi, fun _ _ _ _ he => he⟩
  · intro t h
    cases h

/-! ### Typed positions step through no primitive or handle [TYPE-12]

`typedAt` reads a place's type along the value walk (`typeAtPath`), and
`RowEdit.addressTy` along the physical route, which steps from no primitive or
handle type. Lawful cells may give a primitive a field or a handle an element
(`LawfulCells` asks nothing of them), so the walk refuses those steps too, and
a typed place under a binding has its address. -/

/-- A store whose binding `w` holds `v`. -/
def walkStore (v : Owned) : Store := { roots := [(.binding ([], 0) "w", .owned v)] }

/-- `w` declared of type `t`. -/
def walkRoot (t : T) : Root → Option T
  | .binding _ "w" => some t
  | _ => none

/-- Whether the walk gives the place of `w` at `path` type `want`, and the
type its route gives. -/
def walkTypes (tc : TypeCells T) (t : T) (v : Owned) (path : Path) (want : T) : Bool × Option T :=
  let q : Place := ⟨.binding ([], 0) "w", path⟩
  (typedAt tc (walkStore v) (walkRoot t) want q, RowEdit.addressTy tc (walkStore v) (walkRoot t) q)

/-- Cells in which the primitive `u64` lists a field of its own type. -/
def primitivePartCells : TypeCells T :=
  { selectionCells 0 false with
    fields := fun t => if t == "u64" then ["u64"] else (selectionCells 0 false).fields t }

example : LawfulCells primitivePartCells := by
  refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · intro t _ h c n _ i k _ _ he
    exact he
  · intro t _ h c
    exact ⟨fun _ hi => hi, fun _ _ _ _ he => he⟩
  · intro t h
    cases h

/-- Cells in which the handle `Shared` has the element type `u64`. -/
def handleElementCells : TypeCells T :=
  { selectionCells 0 false with
    elem := fun t => if t == "Shared" then some "u64" else (selectionCells 0 false).elem t
    handle := fun t => t == "Shared" }

example : LawfulCells handleElementCells := by
  refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · intro t _ h c n _ i k _ _ he
    exact he
  · intro t _ h c
    exact ⟨fun _ hi => hi, fun _ _ _ _ he => he⟩
  · intro t h
    cases h
  · intro t ht
    refine ⟨?_, rfl⟩
    show (t == "Shared") = false
    cases hs : t == "Shared" with
    | false => rfl
    | true =>
      rw [beq_iff_eq.mp hs] at ht
      exact absurd ht (by decide)

#eval expectEq "walkPrimitiveParts: a part of a primitive has no type"
  (walkTypes primitivePartCells "Pair" (strct [strct [u 1], u 2]) [0, 0] "u64") (false, none)
#eval expectEq "walkHandleElement: an element of a handle has no type"
  (walkTypes handleElementCells "Shared" (.handle ([], 0)) [Layout.slots, 0] "u64") (false, none)
#eval expectEq "walk controls: a struct field and a storage slot"
  [walkTypes primitivePartCells "Pair" (strct [u 1, u 2]) [1] "u64",
    walkTypes handleElementCells "Slots<u64>" (storage 1 1 0 [some (u 1)]) [Layout.slots, 0] "u64"]
  [(true, some "u64"), (true, some "u64")]

/-! ### Argument places step only through parts [TYPE-12]

A reference argument's or an update target's place passes the layout check
(`argumentLayoutTyped`) only where each payload and element step leaves a type
that is neither primitive nor a handle, as a field step does: a primitive has no
parts and a handle's are reached through its object. Lawful cells may give a
primitive a variant or a handle an element type, and the check refuses a step
into either. -/

/-- Cells in which the primitive `u64` also lists the variant `[u64]`. -/
def primitivePayloadCells : TypeCells T :=
  { selectionCells 0 false with
    variants := fun t => if t == "u64" then [["u64"]] else (selectionCells 0 false).variants t }

example : LawfulCells primitivePayloadCells := by
  refine ⟨?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · intro t _ h c n _ i k _ _ he
    exact he
  · intro t _ h c
    exact ⟨fun _ hi => hi, fun _ _ _ _ he => he⟩
  · intro t h
    cases h

/-- Whether the place `y` of type `ty` reaches by `steps` passes the layout
check of a reference argument. -/
def layoutAt (tc : TypeCells T) (ty : T) (steps : List (StepR T)) : Bool :=
  argumentLayoutTyped tc ({ params := [("y", ty, .ref)] } : Body T) (at_ "y" (.deref :: steps))

#eval expectEq "layoutPrimitivePayload, layoutHandleElement: no step leaves a primitive or a handle"
  (layoutAt primitivePayloadCells "Pair" [.field 0, .payload 0 0],
    layoutAt handleElementCells "BoxHandle" [.field 1, .index "Shared" 0])
  (false, false)
#eval expectEq "layout controls: a struct field, an enum payload field and a storage index"
  [layoutAt primitivePayloadCells "Pair" [.field 0],
    layoutAt primitivePayloadCells "E" [.payload 0 0],
    layoutAt handleElementCells "Slots<u64>" [.index "Slots<u64>" 0]]
  [true, true, true]

def zeroFirstField (v : Owned) : Lowered :=
  { prog := [{
      locals := [("w", "Pair", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit v))] [1],
        nd [.update (at_ "w" [.field 0]) 1 [] []] [2],
        nd [.scopeExit [["w"]]] [3], nd [retStatus 0] []] },
    { params := [("v", "u64", .own)], result := some "u64",
      nodes := [nd [.ret (some (.leaf (lit (u 0)))) none] []] }] }

def pairFieldUpdate := zeroFirstField (strct [u 1, u 1])
def lengthFieldUpdate := zeroFirstField (storage 1 1 0 [some (u 1)])

/-- Whether a fresh step from binding `x` of the update's frame fits its
parent in the store the call is made in (`RowEdit.parentFits`). -/
def updateParentFits (tc : TypeCells T) (L : Lowered) (x : String) (a : StepR T) : Bool :=
  match stepAt L (0, 1) with
  | some (m, f, .ok store _ _) =>
    let frames := (rootFrame m).map (·.1.frames) |>.getD []
    RowEdit.parentFits tc store (stackRootTy L.prog { node := some } frames store) (.one (Place.binding f.act x)) a
  | _ => false

/-- Program checks other than call typing, using the same cells as
the frame and step checks below. -/
def fieldUpdatePremises (tc : TypeCells T) (L : Lowered) : Bool :=
  accepted tc L.pr L.prog && programFormed tc L.pr L.prog && programArgsApart tc L.pr L.prog &&
    tailArgsFromParams tc L.pr L.prog && rowsCover tc L.pr L.prog && writesFromRows L.prog &&
    refArgsApart tc L.pr L.prog && namesFormed L.prog &&
    entryHasNoParameter L.prog && constantsHeld tc L.prog (Machine.start L).store

def fieldUpdateCall (tc : TypeCells T) (L : Lowered) (layout : Bool) : Bool :=
  match stepAt L (0, 1), L.prog[0]? with
  | some (m, f, .ok store evs (.call _ _ [d] _)), some b =>
    let p := at_ "w" [.field 0]
    d == (Place.binding f.act "w").below [0] && (m.store.get? d).map natOf == some 1 &&
      (RowEvent.accesses evs).any (fun a => a.kind == .read && !a.updateTarget && a.place == d) &&
      (resolvePlace tc b (valOf [] f.act) store f.act p).any (Held.ref d).selects &&
      stepsTyped tc b p && b.placeTy tc p == some "u64" && argumentLayoutTyped tc b p == layout
  | _, _ => false

/-- Check the actual waiting frame with the saved destination pending.
The ordinary fixture's stackChecks uses the default cells. -/
def fieldUpdateReturn (tc : TypeCells T) (L : Lowered) : Bool :=
  match stepAt L (1, 0), nodeAt? tc L.prog L.pr 0 2 with
  | some (m, f, .ok store evs (.ret [.int w sign n])), some (c, a, _) =>
    match m.strands.head?.map (·.frames) with
    | some [top, g] =>
      let d := (Place.binding g.act "w").below [0]
      let val := valOf [] f.act
      g.point == (0, 2) && f.dests == [d] && a.live.contains "w" && n == 0 &&
        (m.store.get? (Place.binding f.act "v")).map natOf == some 1 &&
        stepRealizes tc val L.prog { node := some } L.pr 1 0 m.store f.act (stepStoreBefore L m) [top, g]
          (.ok store evs (.ret [.int w sign n])) &&
        frameAgrees tc (valOf [] g.act) m.store m.trace (frameTypes L [top, g] m.store) c.body g.act [d] [] a &&
        waitsHeld tc L.prog L.pr m.store 0 2 g.act 1 f.act f.dests
    | _ => false
  | _, _ => false

def fieldUpdateResumed (tc : TypeCells T) (L : Lowered) (fit : Bool) : Bool :=
  match stepAt L (0, 2) with
  | some (m, f, _) =>
    let q := Place.binding f.act "w"
    match m.store.get? q, m.store.get? (q.below [0]) with
    | some (.owned v), some (.owned (.int _ _ n)) =>
      n == 0 && (m.store.get? (q.below [1])).map natOf == some 1 &&
        fitsTy tc "Pair" v == fit &&
        ((tc.elem "Pair").isNone || (!tc.window "Pair" && !windowShaped tc "Pair" v))
    | _, _ => false
  | none => false

#guard fieldUpdatePremises (selectionCells 0 false) pairFieldUpdate
#guard callsTyped (selectionCells 0 false) pairFieldUpdate.prog
#guard selectionRealizes (selectionCells 0 false) pairFieldUpdate 0
#guard selectionAgrees (selectionCells 0 false) pairFieldUpdate (0, 1)
#guard fieldUpdateCall (selectionCells 0 false) pairFieldUpdate true
#guard selectionRealizes (selectionCells 0 false) pairFieldUpdate 1
#guard updateParentFits (selectionCells 0 false) pairFieldUpdate "w" (.field 0)
#guard selectionAgrees (selectionCells 0 false) pairFieldUpdate (1, 0)
#guard fieldUpdateReturn (selectionCells 0 false) pairFieldUpdate
#guard fieldUpdateResumed (selectionCells 0 false) pairFieldUpdate true
#guard selectionAgrees (selectionCells 0 false) pairFieldUpdate (0, 2)

#guard fieldUpdatePremises pairStorageCells lengthFieldUpdate
#guard selectionRealizes pairStorageCells lengthFieldUpdate 0
#guard selectionAgrees pairStorageCells lengthFieldUpdate (0, 1)
#guard fieldUpdateCall pairStorageCells lengthFieldUpdate false
#guard !updateParentFits pairStorageCells lengthFieldUpdate "w" (.field 0)
#guard !selectionRealizes pairStorageCells lengthFieldUpdate 1
#guard selectionAgrees pairStorageCells lengthFieldUpdate (1, 0)
#guard fieldUpdateReturn pairStorageCells lengthFieldUpdate
#guard fieldUpdateResumed pairStorageCells lengthFieldUpdate false
#guard !selectionAgrees pairStorageCells lengthFieldUpdate (0, 2)
#guard !callsTyped pairStorageCells lengthFieldUpdate.prog

/-! ### Updating a payload after the discriminant changes [OP-12, STATE-2]

The full storage fits either payload. The result, with one vacant
slot, fits only the first. A marked take and an exact destination
both identify field 0 even when it belongs to the second variant. A
freshly written payload step needs the parent's current variant
(`RowEdit.parentFits`, 4e875a83a), so the update's accesses are held only
while the first variant is current. -/

def payloadCells : TypeCells T :=
  { selectionCells 0 false with
    variants := fun t => if t == "Either" then [["Slots<u8>"], ["Array<u8>"]] else cells.variants t }

example : LawfulCells payloadCells := by
  obtain ⟨h, hc, hr, hp, _, hd⟩ := selectionCellsLawful false
  refine ⟨h, hc, hr, hp, ?_, hd⟩
  intro t hs
  cases hs

def replaceThenUpdatePayload (tag : Nat) : Lowered :=
  let replacement := Owned.agg false tag (.full (full [.int 8 false 1]) .nil)
  { prog := [{
      locals := [("e", "Either", .own), ("old", "Either", .own)],
      nodes := [
        nd [.init "e" (.leaf (lit eitherWindow))] [1],
        nd [.init "old" (.leaf (mv (B "e"))),
            .assign (B "e") (.leaf (lit replacement)),
            .update (at_ "e" [.payload 0 0]) 1 [] []] [2],
        nd [.scopeExit [["e", "old"]]] [3], nd [retStatus 0] []] },
    { params := [("v", "Slots<u8>", .own)], result := some "Slots<u8>",
      nodes := [nd [.scopeExit [["v"]]] [1],
        nd [.ret (some (.leaf (lit (storage 0 1 0 [none])))) none] []] }] }

def payloadUpdateCall (L : Lowered) (active : Bool) : Bool :=
  match stepAt L (0, 1), nodeAt? payloadCells L.prog L.pr 0 1 with
  | some (m, f, .ok store evs (.call entry args [d] resume)), some (c, a, node) =>
    let p := at_ "e" [.payload 0 0]
    let val := valOf [] f.act
    let ctl := Control.call entry args [d] resume
    let variants := fun st => variantsProved (fun q => q.holds payloadCells val st f.act) p
    variants m.store && variants store == active && argumentLayoutTyped payloadCells c.body p &&
      d == (Place.binding f.act "e").below [0] && (store.get? d).isNone &&
      (resolvePlace payloadCells c.body val store f.act p).any (Held.ref d).selects &&
      updateArgMatches evs (full [.int 8 false 1]) &&
      stepActs c 0 L.prog { node := some } ((rootFrame m).map (·.1.frames) |>.getD []) val m.store f.act (stepStoreBefore L m) a node
        store evs ctl == active &&
      fitsAfter c store f.act a node.evs [d]
  | _, _ => false

def payloadUpdateReturn (L : Lowered) : Bool :=
  match stepAt L (1, 1), nodeAt? payloadCells L.prog L.pr 0 2 with
  | some (m, f, .ok store evs (.ret [v])), some (c, a, _) =>
    match m.strands.head?.map (·.frames) with
    | some [top, g] =>
      let d := (Place.binding g.act "e").below [0]
      g.point == (0, 2) && f.dests == [d] && a.live.contains "e" &&
        fitsTy payloadCells "Slots<u8>" v && !fitsTy payloadCells "Array<u8>" v &&
        stepRealizes payloadCells (valOf [] f.act) L.prog { node := some } L.pr 1 1 m.store f.act (stepStoreBefore L m)
          [top, g] (.ok store evs (.ret [v])) &&
        frameAgrees payloadCells (valOf [] g.act) m.store m.trace (frameTypes L [top, g] m.store) c.body g.act [d] [] a &&
        waitsHeld payloadCells L.prog L.pr m.store 0 2 g.act 1 f.act f.dests
    | _ => false
  | _, _ => false

def payloadUpdateResumed (L : Lowered) (tag : Nat) : Bool :=
  match stepAt L (0, 2) with
  | some (m, f, _) =>
    match m.store.get? (Place.binding f.act "e") with
    | some (.owned v) =>
      decide (v = .agg false tag (.full (storage 0 1 0 [none]) .nil)) &&
        fitsTy payloadCells "Either" v == (tag == 0)
    | _ => false
  | _ => false

#guard fieldUpdatePremises payloadCells (replaceThenUpdatePayload 0)
#guard callsTyped payloadCells (replaceThenUpdatePayload 0).prog
#guard selectionRealizes payloadCells (replaceThenUpdatePayload 0) 0
#guard selectionAgrees payloadCells (replaceThenUpdatePayload 0) (0, 1)
#guard payloadUpdateCall (replaceThenUpdatePayload 0) true
#guard updateParentFits payloadCells (replaceThenUpdatePayload 0) "e" (.payload 0 0)
#guard selectionRealizes payloadCells (replaceThenUpdatePayload 0) 1
#guard selectionAgrees payloadCells (replaceThenUpdatePayload 0) (1, 0)
#guard selectionRealizes payloadCells (replaceThenUpdatePayload 0) 0 (fn := 1)
#guard selectionAgrees payloadCells (replaceThenUpdatePayload 0) (1, 1)
#guard payloadUpdateReturn (replaceThenUpdatePayload 0)
#guard payloadUpdateResumed (replaceThenUpdatePayload 0) 0
#guard selectionAgrees payloadCells (replaceThenUpdatePayload 0) (0, 2)

#guard fieldUpdatePremises payloadCells (replaceThenUpdatePayload 1)
#guard callsTyped payloadCells (replaceThenUpdatePayload 1).prog
#guard selectionRealizes payloadCells (replaceThenUpdatePayload 1) 0
#guard selectionAgrees payloadCells (replaceThenUpdatePayload 1) (0, 1)
#guard payloadUpdateCall (replaceThenUpdatePayload 1) false
#guard !updateParentFits payloadCells (replaceThenUpdatePayload 1) "e" (.payload 0 0)
#guard selectionAgrees payloadCells (replaceThenUpdatePayload 1) (1, 0)
#guard selectionRealizes payloadCells (replaceThenUpdatePayload 1) 0 (fn := 1)
#guard selectionAgrees payloadCells (replaceThenUpdatePayload 1) (1, 1)
#guard payloadUpdateReturn (replaceThenUpdatePayload 1)
#guard payloadUpdateResumed (replaceThenUpdatePayload 1) 1
#guard !selectionAgrees payloadCells (replaceThenUpdatePayload 1) (0, 2)
#guard !selectionRealizes payloadCells (replaceThenUpdatePayload 1) 1

/-! ### An update of a field of the shared state [OP-12, SHARE-2]

The caller updates a field of an object's state inside its atomic statement,
so the place its call saved lies in the state and in no binding of a waiting
frame. A context it started waits for the same object when the callee
returns. The second lowering saves the whole state as the destination, and
the returned word then replaces the struct. -/

def stateFieldUpdate : Lowered :=
  { prog := [{
      locals := [("h", "Shared<Outer>", .own), ("g", "Shared<Outer>", .own), ("v", "Outer", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (strct [strct [u 1], u 2]))) "Outer"] [1],
        nd [.handle "g" (B "h")] [2],
        nd [.start 1 [mv (B "g")] none] [3],
        nd [.atomicBegin "v" (B "h") []] [4],
        nd [.update (via "v" [.field 1]) 2 [] []] [5],
        nd [.atomicEnd "v"] [6],
        nd [.scopeExit [["v"]]] [7],
        nd [.join] [8],
        nd [.scopeExit [["h", "g"]]] [9],
        nd [retStatus 0] []] },
    { params := [("h", "Shared<Outer>", .own)], locals := [("w", "Outer", .ref)], result := some "unit",
      nodes := [
        nd [.atomicBegin "w" (B "h") []] [1],
        nd [.atomicEnd "w"] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [.scopeExit [["h"]]] [4],
        nd [retUnit] []] },
    { params := [("old", "u64", .own)], result := some "u64",
      nodes := [nd [.ret (some (.leaf (lit (u 9)))) none] []] }] }

def stateWholeSaved : Lowered :=
  { stateFieldUpdate with
    patch := [((0, 4), patchRow (fun _ v => v) fun
      | .call e args [q] r => .call e args [⟨q.root, []⟩] r
      | ctl => ctl)] }

/-- The machine at the callee's return, where the started context waits for the
object, and the machine after the return: the path of the saved destination,
which lies in the state the caller's statement holds, what the checks of each
machine find, and whether the state is then `after`. -/
private def stateFieldReturn (L : Lowered) (after : Owned) :
    Option (List Path × List Finding × List Finding × Bool) := do
  let (waiting, _, _) ← stepAt L (2, 0)
  let started ← waiting.strand? [0]
  let .atomic o _ _ _ := started.mode | none
  let st ← waiting.strand? []
  let [callee, caller] := st.frames | none
  guard (st.holding == [o] && caller.point == (0, 5) && callee.point == (2, 0) &&
    callee.dests.all (·.root == .state o))
  let resumed ← stepBy L {} waiting []
  guard (((← resumed.strand? []).frames.map (·.point)) == [(0, 5)])
  return (callee.dests.map (·.path), machineChecks cells L [] waiting [], machineChecks cells L [] resumed [],
    resumed.store.get? ⟨.state o, []⟩ == some (.owned after))

#guard premisesHold stateFieldUpdate
#guard realizedThroughout (checkRun stateFieldUpdate)
#eval expectEq "state field update's rows, stack and trace" (checkUpdate stateFieldUpdate) []
#eval expectEq "a return to a field of the state while a context waits for the object"
  (stateFieldReturn stateFieldUpdate (strct [strct [u 1], u 9])) (some ([[1]], [], [], true))
#guard premisesHold stateWholeSaved
#eval expectEq "a return to the whole state replaces the struct"
  ((stateFieldReturn stateWholeSaved (u 9)).map fun (paths, _, found, replaced) =>
    (paths, found.contains ("FrameAgrees", "function 0 node 5"), replaced))
  (some ([[]], true, true))

/-- Move the only box out of slot zero for an in-place update. The
callee returns it unchanged [OP-12]. -/
def updateSlot : Lowered :=
  { prog := [{
      locals := [("w", "Slots<Box<u64>>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [boxed (u 4)])))] [1],
        nd [.update (at_ "w" [.index "Slots<Box<u64>>" 0]) 1 [] []] [2],
        nd [.scopeExit [["w"]]] [3], nd [retStatus 0] []] },
    { params := [("v", "Box<u64>", .own)], result := some "Box<u64>",
      nodes := [nd [.ret (some (.leaf (mv (B "v")))) none] []] }],
    facts := [(0, .ltLen 0 (B "w"))] }

/-- Test the local implication at writeback. Compare the waiting
store to one with only its length changed to zero. The latter is a
constructed state, with no claim that a run reaches it. Both have
the same vacant physical slot and the same declared element type. -/
def slotResultChecks : Option (List (Bool × Bool × Bool)) := do
  let some (m, f, .ok s _ (.ret [v])) := stepAt updateSlot (1, 0) | none
  let [_, g] := (← m.strands.head?).frames | none
  let [d] := f.dests | none
  let (c, a, _) ← nodeAt? cells updateSlot.prog updateSlot.pr 0 2
  let root := Place.binding g.act "w"
  let original := s.dropActivation f.act
  guard (g.point == (0, 2) && d == root.below (Layout.slotPath 0) && a.holders.isEmpty &&
    wordAt original root Layout.len == some 1 && fitsTy cells "Box<u64>" v)
  let shorter ← original.put (root.below [Layout.len]) (some (.owned (u 0)))
  [original, shorter].mapM fun before => do
    let rt := frameTypes updateSlot [g] before
    let agrees := fun (st : Store) (holes : List Place) =>
      frameAgrees cells (valOf [] g.act) st m.trace (frameTypes updateSlot [g] st) c.body g.act holes [] a
    guard ((before.get? d).isNone && typedAt cells before rt "Box<u64>" d && agrees before [d])
    let after ← before.put d (some (.owned v))
    guard (after.get? d == some (.owned v))
    return (slotFilled cells before rt d, pendingPosition cells before rt "Box<u64>" d, agrees after [])

#guard premisesHold updateSlot
#eval expectEq "slot update with a marked take and a successful return"
  (let r := checkRun updateSlot
   (r.exit, r.of "realizes" ++ r.of "RowEventsAgree" ++ r.of "FrameAgrees" ++ r.of "StaticValidityIsRefValid"))
  (some 0, [])
#eval expectEq "slot counted by the window, pending position, agreement after writeback"
  slotResultChecks (some [(true, true, true), (false, false, false)])

/-- A marked take leaves a hole in the origin of the other argument.
In the second program the intermediate range includes the hole, but
its final index picks the other slot [OP-12, REF-4]. -/
def takeBesideArgument (slots : Bool) : Lowered :=
  let left := strct [u 4]
  let pair := strct [left, u 5]
  let range := at_ "x" [.range "Array<Outer>" 0 2]
  let dst := if slots then range.extend [.index "Range<Outer>" 0] else at_ "x" [.field 0]
  let arg := if slots then range.extend [.index "Range<Outer>" 1, .field 1] else at_ "x" [.field 1]
  let ty := if slots then "Outer" else "Inner"
  let value := if slots then full [pair, strct [strct [u 6], u 7]] else pair
  { prog := [{
      locals := [("x", if slots then "Array<Outer>" else "Outer", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit value))] [1],
        nd [.update dst 1 [.ref arg] []] [2],
        nd [.scopeExit [["x"]]] [3], nd [retStatus 0] []] },
    { params := [("old", ty, .own), ("right", "u64", .ref)], result := some ty,
      row := [rowReads "right"],
      nodes := [nd [.read (via "right")] [1], nd [.ret (some (.leaf (mv (B "old")))) none] []] }],
    facts := if slots then [(0, .le 0 2), (0, .leLen 2 (B "x")), (0, .ne 0 1)] else [] }

def takeBesideChecks (slots : Bool) : Option (Bool × Bool × Bool) := do
  let l := takeBesideArgument slots
  let (m, f, .ok s events (.call (1, 0) args [d] (0, 2))) ← stepAt l (0, 1) | none
  let root := Place.binding f.act "x"
  let ty := if slots then "Array<Outer>" else "Outer"
  let right := root.below (if slots then Layout.slotPath 1 ++ [1] else [1])
  let old := if slots then strct [strct [u 4], u 5] else strct [u 4]
  guard (d == root.below (if slots then Layout.slotPath 0 else [0]) &&
    m.store.get? d == some (.owned old) && updateArgMatches events old &&
    args == [("old", .owned old), ("right", .ref right), (entryName "right", .ref right)] &&
    (s.get? d).isNone && s.get? right == some (.owned (u (if slots then 7 else 5))))
  let (entry, callee, _) ← stepAt l (1, 0)
  let (resumed, _, _) ← stepAt l (0, 2)
  guard (callee.dests == [d] && entry.store.get? right == s.get? right &&
    heldTargets entry.store (.binding callee.act (entryName "right")) == [right] &&
    resumed.store.get? root == m.store.get? root)
  return (holdsFitExcept cells m.store ty root [], holdsFitExcept cells s ty root [d],
    holdsFitExcept cells s ty root [])

#eval expectEq "field and slot takes beside a reference, admission"
  ([false, true].map fun b => premisesHold (takeBesideArgument b)) [true, true]
#eval expectEq "fit before the take, with the destination exempt and without it"
  ([false, true].map takeBesideChecks) [some (true, true, false), some (true, true, false)]
#eval expectEq "field and slot takes beside a reference, entry and resumption"
  ([false, true].map fun b =>
    let r := checkRun (takeBesideArgument b)
    (r.exit, r.of "realizes" ++ r.of "RowEventsAgree" ++ r.of "FrameAgrees" ++ r.of "StaticValidityIsRefValid"))
  [(some 0, []), (some 0, [])]

/-- Restoring a second root puts it first. A proof comparing the root
lists would lose this case even though every lookup is restored. -/
def restoreSecondRoot : Option (Bool × Bool × Bool) := do
  let x := Place.binding oneAct "x"
  let y := Place.binding oneAct "y"
  let s : Store := { acts := [oneAct], roots := [(x.root, .owned (u 1)), (y.root, .owned (u 2))] }
  let t ← s.put y none
  let r ← t.put y (s.get? y)
  return (r.roots == s.roots, r.acts == s.acts, r.get? x == s.get? x && r.get? y == s.get? y)

#eval expectEq "restoration preserves activations and lookups across a root reorder"
  restoreSecondRoot (some (false, true, true))

/-- Remove the last element, then select a reference argument in the same node. -/
def popThenSelect (steps : List (StepR T)) : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("x", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 5, u 6, u 7])))] [1],
        nd [.pop (B "w") "x", .call 1 [.ref (at_ "w" steps)] [] none false] [2],
        nd [.scopeExit [["w", "x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowReads "p"],
      nodes := [nd [.read (via "p")] [1], nd [retUnit] []] }] }

/-- Both indices are in bounds on entry to node 1. After the removal
only index 1 still selects an element when the call takes its argument.
The judgment refuses both [OP-4]: the removal writes `w`'s length earlier
in the row, so the entry's bound no longer proves the index at the call's
formation (`indexAtFormationRejection`). The run still separates them. -/
def popThenPass (i : Sym) : Lowered := popThenSelect [.index "Slots<u64>" i]

#guard premisesBesideAcceptance (popThenPass 1) && argSlotAt (popThenPass 1) 1 true
#guard realizedThroughout (checkRun (popThenPass 1))
#guard ((checkRun (popThenPass 1)).of "FrameAgrees").isEmpty
#guard (checkRun (popThenPass 1)).exit == some 0
#guard premisesBesideAcceptance (popThenPass 2) && argSlotAt (popThenPass 2) 2 false
#guard (checkRun (popThenPass 2)).stuck (popThenPass 2)
#eval expectEq "popThenPass 2's first frame disagreement"
  (((checkRun (popThenPass 2)).of "FrameAgrees").take 1) ["function 1 node 0"]
#eval expectEq "popThenPass 2's first unrealized step" (firstUnrealized (popThenPass 2))
  (some "function 0 node 1: what it leaves")

/-- At the call, the call's argument check (`callArgsMatch`) and, within
it, the bound of the full written path in the store the row leaves
(`boundedIn`): the pop has shortened `w` to length 2. -/
private def popArgChecks (i : Sym) : Option (Bool × Bool) := do
  let L := popThenPass i
  let (_, f, .ok store es ctl) ← stepAt L (0, 1) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 1
  return (callArgsMatch c L.prog Sym.own store f.act a node.evs es ctl,
    boundedIn (fun q => q.holds c.tc Sym.own store f.act) (at_ "w" [.index "Slots<u64>" i]))

#eval expectEq "the judgment's refusals of the removals before a formation"
  ([popThenPass 1, popThenPass 2].map rejectionsOf)
  [["OP-4 at node 1"], ["OP-4 at node 1"]]
#eval expectEq "popThenPass 1's argument check and bound at the call" (popArgChecks 1) (some (true, true))
#eval expectEq "popThenPass 2's argument check and bound at the call" (popArgChecks 2) (some (false, false))

/-- Both arguments end at slot 1. Only the shorter intermediate range
ends within the length at the call [REF-4]. As for `popThenPass`, the
judgment refuses both: the range's upper bound is asked of the state after
the row's earlier removal (`boundAtFormation`). -/
def popThenSlice (hi : Sym) : Lowered :=
  { popThenSelect [.range "Slots<u64>" 1 hi, .index "Slots<u64>" 0] with
    facts := [(0, .le 1 hi), (0, .leLen hi (B "w"))] }

#guard premisesBesideAcceptance (popThenSlice 2) && argSlotAt (popThenSlice 2) 1 true
#guard realizedThroughout (checkRun (popThenSlice 2))
#guard ((checkRun (popThenSlice 2)).of "FrameAgrees").isEmpty
#guard (checkRun (popThenSlice 2)).exit == some 0
#guard premisesBesideAcceptance (popThenSlice 3) && argSlotAt (popThenSlice 3) 1 true
#eval expectEq "popThenSlice 3's first unrealized step" (firstUnrealized (popThenSlice 3))
  (some "function 0 node 1: what it leaves")
#eval expectEq "the judgment's refusals of the ranges after a removal"
  ([popThenSlice 2, popThenSlice 3].map rejectionsOf)
  [["REF-4 at node 1"], ["REF-4 at node 1"]]

/-! ### Named constants the code gives (#1116)

The code of `constRef` and of `constLocal` with `C` given a `Pair`, which the
machine's start binds to `C`'s root [CONST-2]: each program meets every
premise, the constants premise among them (`constantsHeld`), every step
realizes its node, no statement the run checks fails, every frame agrees and
the run ends with status 0. -/

/-- `constRef`'s program, its code giving `C` a `Pair`. -/
def constRefHeld : Lowered := { prog := constRef.prog, consts := [("C", strct [u 1, u 2])] }

#guard missesOnly constRefHeld []
#guard realizedThroughout (checkRun constRefHeld)
#guard !(checkRun constRefHeld).stuck constRefHeld
#guard (checkRun constRefHeld).exit == some 0
#eval expectEq "constRefHeld's findings" ((checkRun constRefHeld).findings.map (·.1)) []

/-- `constLocal`'s program, its code giving `C` a `Pair`. -/
def constLocalHeld : Lowered := { prog := constLocal.prog, consts := [("C", strct [u 1, u 2])] }

#guard missesOnly constLocalHeld []
#guard realizedThroughout (checkRun constLocalHeld)
#guard !(checkRun constLocalHeld).stuck constLocalHeld
#guard (checkRun constLocalHeld).exit == some 0
#eval expectEq "constLocalHeld's findings" ((checkRun constLocalHeld).findings.map (·.1)) []

/-! ### An update of a named constant's field [CONST-2, SET-1, OP-12]

`set K.a = h(K.a)` is a copy update whose target is rooted at the named
constant `K`. The draft refuses it: no row writes a path rooted at a const item
[CONST-2], and such a place is never writable [SET-1, OP-12]. At run time a
constant admits only reads (`Access.admitted`), so `h`'s return writes
undefined (`lifecycleWrite`, `whyWriteUndefined`). The row cover refuses the
update's target (`underRow`), so the program misses exactly `rowsCover`; its
run is the same either way. A copy of `K.a` into a local, and `constRefHeld`'s
reference to `C` passed to a read-only parameter, write no constant and meet
every premise. -/

/-- The reasons the strands of a run's last machine are stuck. -/
def stuckReasons (L : Lowered) (r : Report) : List String :=
  (stopsOf L {} r.machine).filterMap fun (_, x) =>
    match x with
    | .stuck e => some e
    | _ => none

/-- `main` makes the copy update `set K.a = h(K.a)`; `h` returns a `u64`. -/
def constUpdate : Lowered :=
  { prog := [{
      consts := [("K", "Pair")],
      nodes := [
        nd [.update ⟨.constant "K", [.field 0]⟩ 1 [] []] [1],
        nd [retStatus 0] []] },
    { params := [("v", "u64", .own)], result := some "u64",
      nodes := [nd [.ret (some (.leaf (lit (u 0)))) none] []] }],
    consts := [("K", strct [u 1, u 2])] }

#eval expectEq "constUpdate's missing premises" (premisesMissed constUpdate) ["rowsCover"]
#eval expectEq "constUpdate's run: stuck at h's return, writing undefined"
  (stepsAt (checkRun constUpdate).machine (· == (1, 0)), stuckReasons constUpdate (checkRun constUpdate),
    (checkRun constUpdate).exit)
  (true, [whyWriteUndefined], none)

/-- `main` copies `K.a` into a local. -/
def constCopy : Lowered :=
  { prog := [{
      consts := [("K", "Pair")],
      locals := [("v", "u64", .own)],
      nodes := [
        nd [.init "v" (.leaf (bare ⟨.constant "K", [.field 0]⟩))] [1],
        nd [.scopeExit [["v"]]] [2],
        nd [retStatus 0] []] }],
    consts := [("K", strct [u 1, u 2])] }

#eval expectEq "constCopy's missing premises, findings and exit"
  (premisesMissed constCopy, (checkRun constCopy).findings.map (·.1), (checkRun constCopy).exit)
  ([], [], some 0)
#guard realizedThroughout (checkRun constCopy)

/-! ### A write through a binding with no holder (#929)

`WritesUnderRow` and `EffectCover`. The caller passes `&x` to a function
declaring only a read. At its first node the code reads through `p` and
copies the reference it read into `z`. The graph gives
`z` no declaration. It leaves scope in the same node, so no live binding or
holder names it at either node boundary, and no release takes it. A scope
end records the event and the binding still exists in the activation. The
next node assigns through `z^`. With no holder, `resolve` keeps the referent
step, so `selStep` follows the copy to the caller's `x`. The patches give
the copy and the assignment to that place. No source can name `z` here.

There is only one strand and one possible next step until the return from
the entry function. No step creates an object. The derivation answers no
query, and the valuation is constant. The cells' slot maps are the identity
or addition modulo capacity, injective below capacity, and no type is
segmented. The guards check the run through its return and the recorded
write at the machine where the frame agrees. The initialization of the
undeclared `z` fails `nodeFormed` [OWN-17], as does the assignment
whose displaced value has no type for release [WIN-4]. Independently, `rowsCover`
requires the location it attributes to be resolved [EFF-2]. Since item 920 a
step writes unchanged a reference it read only at a transfer's node
(`transferBindMatches`), so the copy into `z` realizes no node either. The run is
no longer realized from node 0 of `f`. -/

def unresolvedWrite : Lowered :=
  let x := Place.binding ([], 0) "x"
  { prog := [{
      locals := [("x", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [.call 1 [.ref (B "x")] [] none false] [2],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowReads "p"],
      nodes := [
        nd [.read (via "p"), .init "z" (.leaf (lit (u 0))), .scopeExit [["z"]]] [1],
        nd [.assign (via "z") (.leaf (lit (u 7)))] [2],
        nd [retUnit] []] }],
    patch := [
      ((1, 0), patchRow (fun _ _ => .ref x) id),
      ((1, 1), fun _ => .read x fun old =>
        .write (Place.binding ([], 1) (tempName "old" 0)) old
          (.write x (.owned (u 7)) (.finish (.goto (1, 2)))))] }

#guard
  (let L := unresolvedWrite
   accepted cells L.pr L.prog && programArgsApart cells L.pr L.prog &&
     L.prog.all (·.edgesFormed) && scopesClosed cells L.pr L.prog &&
     resultsLandDead cells L.pr L.prog && !programFormed cells L.pr L.prog)
#eval expectEq "unresolvedWrite's unformed nodes" (unformedNodes unresolvedWrite) [(1, 0), (1, 1)]

-- Declaring z fixes both nodes' form but leaves z^ unresolved. Compare the
-- program premises only, since the scope exit now releases z before the write.
#guard
  (let L := unresolvedWrite
   let callee := L.prog.getD 1 {}
   let declared := { callee with locals := [("z", "u64", .own)] }
   missesOnly { L with prog := L.prog.set 1 declared } ["rowsCover"])

#guard entryHasNoParameter unresolvedWrite.prog
-- `z`'s initialization writes a reference where its source is the word 0
-- (`writesMatchSources`).
#guard firstUnrealized unresolvedWrite == some "function 1 node 0: what it writes"
#guard (checkRun unresolvedWrite).exit == some 0
#guard agreesIn unresolvedWrite (1, 1) fun _ s => s
#guard (match stepAt unresolvedWrite (1, 1), unresolvedWrite.prog[1]? with
  | some (m, f, .ok store evs _), some b =>
    let x := Place.binding ([], 0) "x"
    m.record && !races m.trace && f.act != ([], 0) &&
      !(b.row.any fun e => e.cat == .writes) &&
      (RowEvent.accesses evs).any (fun a => a.writes && a.place == x) &&
      (m.store.get? x).map natOf == some 1 && (store.get? x).map natOf == some 7
  | _, _ => false)
#eval expectEq "unresolvedWrite's missed row premises" (premisesMissed unresolvedWrite) ["rowsCover"]

/-- Check the assignment's target and final write in the running row, using
the actual store before that write and the frame's root types. -/
private def unresolvedAssignmentTyping : Option (Bool × Bool × Bool) := do
  let L := unresolvedWrite
  let (c, a, node) ← nodeAt? cells L.prog L.pr 1 1
  let e ← node.evs.head?
  let .assign p _ := e | none
  let some (m, _, .ok _ es _) := stepAt L (1, 1) | none
  let (st, _) ← rootFrame m
  let accesses := RowEvent.accesses es
  let write ← accesses.getLast?
  let now ← stepStoreBefore L m (accesses.length - 1)
  return (callsTyped cells L.prog, e.temporariesTyped c a,
    RowEdit.editTyped c now (frameTypes L st.frames now) write p)

#eval expectEq "an undeclared assignment target passes call typing but fails temporary and edit typing"
  unresolvedAssignmentTyping (some (true, false, false))

/-! ## A write through a loop-carried reference [REF-1, REF-2]

`RowEventsAgree`, through `RowInvalidationSound`. The two edges into the
head name different fields of the same owner, so the head describes `cur`
by a cover anchored at the owner. The first iteration assigns through the
reference before rebinding it. Both fields hold empty windows, so replacing
the owner by one of the same shape leaves the selected place present and of
the right type. The patched step writes the owner in place of the field. A
cover's location selects every place under its anchor (`concretizesB`), so
the step makes its node's accesses (`accessesMatch`), and realization as
first written took it, as every other step of the run. The analysis keeps
`cur` across a write at its own captured target (`mayProperPrefix`), and the
trace ends it, since the owner is a proper prefix of the field it selects.
`cur` holds the field when the step makes its write, so the write is not at
the place the assignment's path resolves to then (`accessesHeld`, #923)
[REF-1]: the step is the first of the run that does not realize its node.
The lowering's own code (`writeThroughCover`) writes the field, and its run
has no finding. -/

def twoWindows : Owned := strct [empty 1, empty 1]

def writeThroughCover : Lowered :=
  { prog := [{
      locals := [("x", "Top", .own), ("again", "bool", .own), ("cur", "Slots<E>", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit twoWindows))] [1],
        nd [.init "again" (.leaf (lit (bool true)))] [2],
        nd [.formRef "cur" (at_ "x" [.field 0])] [3],
        nd [.branch (B "again")] [4, 7],
        nd [.assign (via "cur") (.leaf (lit (empty 1))), .scopeExit []] [5],
        nd [.formRef "cur" (at_ "x" [.field 1])] [6],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["x", "again", "cur"]]] [8],
        nd [retStatus 0] []] }] }

/-- Keep the reads of the reference and its target and the save of the
old value. Change only the last write, from the field to its owner. -/
def writeCoverAnchor : Lowered :=
  { writeThroughCover with patch := [((0, 4), fun row =>
      match row with
      | .read r k => .read r fun h =>
        match k h with
        | .read p save => .read p fun old =>
          match save old with
          | .write tmp v (.write q _ next) =>
            .write tmp v (.write { q with path := [] } (.owned twoWindows) next)
          | _ => .outside "expected an assignment"
        | _ => .outside "expected the displaced value"
      | _ => .outside "expected the reference")] }

/-- Inspect the last access and the output holder at the assignment.
The prefix has only two reads and the save to the temporary. There is
no binding event in the prefix, the write or its empty suffix. -/
def coverWriteCheck (L : Lowered) : Option (Bool × Bool) := do
  let (m, f, .ok store evs ctl) ← stepAt L (0, 4) | none
  let (st, _) ← rootFrame m
  let (c, input, node) ← nodeAt? cells L.prog L.pr 0 4
  let out ← ((analyzeBody cells (L.pr 0) c.body).pass.outs[4]?).bind id
  let h ← out.holders.find? (·.name == "cur")
  let [.access a none, .access b none, .access t none, .access w none] := evs | none
  let r := Root.binding f.act "cur"
  let x := Place.binding f.act "x"
  let q := x.below [0]
  let v := valOf [] f.act
  let pre := [RowEvent.access a none, .access b none, .access t none]
  let old ← m.store.get? q
  let before ← m.store.put t.place (some old)
  guard (a.kind == .read && a.place == Place.binding f.act "cur" && b.kind == .read && b.place == q &&
    t.kind == .write && t.place == Place.binding f.act (tempName "old" 0) && w.kind == .write &&
    h.invalid.isNone && heldTargets before r == [q] && before.placeExists q &&
    refValid (m.afterRow st.id before pre).trace r &&
    h.targets.any fun l => locHolds cells v before f.act l [q] none)
  guard (accessesMatch cells v m.store (stepStoreBefore L m) f.act ctl.pendingDest (RowEvent.accesses evs)
    (nodeAccesses (keyWidths v) c input node.evs))
  return (w.place == x, refValid (m.afterRow st.id store evs).trace r)

#guard premisesHold writeThroughCover && entryHasNoParameter writeThroughCover.prog
#guard coveredAt writeThroughCover 0 4 "cur"
#guard (checkRun writeThroughCover).exit == some 0 && (checkRun writeThroughCover).findings.isEmpty
#guard agreesIn writeCoverAnchor (0, 4) fun _ s => s
#guard coverWriteCheck writeThroughCover == some (false, true)
#guard coverWriteCheck writeCoverAnchor == some (true, false)
#guard (checkRun writeCoverAnchor).exit == some 0
#eval expectEq "cover anchor write, row agreement" ((checkRun writeCoverAnchor).of "RowEventsAgree")
  ["function 0 node 4"]
#eval expectEq "cover anchor write, first unrealized step" (firstUnrealized writeCoverAnchor)
  (some "function 0 node 4")

/-- Whether the analysis holds reference variable `x` valid after the node at
`pt`, and whether the trace holds it valid after the first step there. -/
def validAfter (L : Lowered) (pt : Pt) (x : String) : Option (Bool × Bool) := do
  let (m, f, .ok store evs _) ← stepAt L pt | none
  let (st, _) ← rootFrame m
  let b ← L.prog[pt.1]?
  let out ← ((analyzeBody cells (L.pr pt.1) b).pass.outs[pt.2]?).bind id
  let h ← out.holders.find? (·.name == x)
  return (h.invalid.isNone, refValid (m.afterRow st.id store evs).trace (.binding f.act x))

/-! ## Separation from the elements of an empty range

`RowEventsAgree`, through `RowInvalidationSound`. The caller passes the same
array twice. Only the first parameter is written, and the second has no
entry in the row, so no caller compared the two (`apartOffRowIn`). The second
gives a local empty range. The derivation answers that the first parameter is
apart from that range, and the analysis keeps the range across the
assignment by it (`mayProperPrefix`). The assignment replaces the range's
base, which ends the range by the trace (`rangePathEnds`). Every step
realizes its node. As first written, an `.apart` answer held where no place
one side selects overlaps one the other selects, so this one held in every
store, the range selecting no element. It now also asks that neither side's
place cover the base of a range the other selects (`Query.holds`), and the
first parameter's place is the range's base: the answer does not hold at
function 1's machines (`apartFailing`), so the premise that the derivation's
answers hold (`ProvesHolds`) is false of the run. -/

def emptyUnderWrite : Lowered :=
  { prog := [{
      locals := [("x", "Array<u64>", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1])))] [1],
        nd [.call 1 [.ref (B "x"), .ref (B "x")] [B "x"] none false] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Array<u64>", .ref), ("q", "Array<u64>", .ref)],
      locals := [("r", "Range<u64>", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.formRange "r" (via "q") 0 0] [1],
        nd [.assign (via "p") (.leaf (lit (full [u 2]))), .scopeExit []] [2],
        nd [.scopeExit [["r"]]] [3],
        nd [retUnit] []] }],
    facts := [(1, .le 0 0), (1, .leLen 0 ⟨.refParam "q", []⟩),
      (1, .apart ⟨.refParam "p", []⟩ ⟨.refParam "q", [.range "Array<u64>" 0 0]⟩)] }

/-- The points of a run at which an `.apart` answer of the running frame's
function does not hold, each with the number of such answers. -/
def apartFailing (L : Lowered) : List (Pt × Nat) :=
  (machinesFrom L 400 (Machine.start L) []).filterMap fun (m, vals) =>
    match rootFrame m with
    | some (_, f) =>
      let n := (L.facts.filter fun (fn, q) =>
        match q with
        | .apart _ _ => fn == f.point.1 && !q.holds cells (valOf vals f.act) m.store f.act
        | _ => false).length
      if n == 0 then none else some (f.point, n)
    | none => none

/-- The number of `.apart` answers a program's derivation lists. -/
def apartAnswers (L : Lowered) : Nat :=
  (L.facts.filter fun (_, q) =>
    match q with
    | .apart _ _ => true
    | _ => false).length

#guard premisesHold emptyUnderWrite && entryHasNoParameter emptyUnderWrite.prog
#guard apartOffRowIn emptyUnderWrite == 1
#eval expectEq "empty range, the points at which its `.apart` answer does not hold" (apartFailing emptyUnderWrite)
  [((1, 0), 1), ((1, 1), 1), ((1, 2), 1), ((1, 2), 1), ((1, 3), 1)]
#guard agreesIn emptyUnderWrite (1, 1) fun _ s => s
#guard (checkRun emptyUnderWrite).exit == some 0
#eval expectEq "empty range, first unrealized step" (firstUnrealized emptyUnderWrite) none
#eval expectEq "empty range, row agreement" ((checkRun emptyUnderWrite).of "RowEventsAgree")
  ["function 1 node 1"]
#eval expectEq "empty range, the range after the assignment" (validAfter emptyUnderWrite (1, 1) "r")
  (some (true, false))

/-! ### An empty range beside a written array

`emptyUnderWrite` with two arrays and both parameters in the row, so the
caller compared the two: the answer that `p^` is apart from `q^[0..0]` is
under the row's entries (`apartOffRowIn`), and holds at every machine of the
callee with the range's base read too. The program is accepted, its run has
no finding, and the range is valid after the assignment by the analysis and
by the trace: the stronger meaning keeps a range beside a written array. -/

def emptyBeside : Lowered :=
  { prog := [{
      locals := [("x", "Array<u64>", .own), ("y", "Array<u64>", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1])))] [1],
        nd [.init "y" (.leaf (lit (full [u 3])))] [2],
        nd [.call 1 [.ref (B "x"), .ref (B "y")] [B "x"] none false] [3],
        nd [.scopeExit [["x", "y"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "Array<u64>", .ref), ("q", "Array<u64>", .ref)],
      locals := [("r", "Range<u64>", .ref)], row := [rowWrites "p", rowReads "q"],
      nodes := [
        nd [.formRange "r" (via "q") 0 0] [1],
        nd [.assign (via "p") (.leaf (lit (full [u 2]))), .scopeExit []] [2],
        nd [.scopeExit [["r"]]] [3],
        nd [retUnit] []] }],
    facts := [(1, .le 0 0), (1, .leLen 0 ⟨.refParam "q", []⟩),
      (1, .apart ⟨.refParam "p", []⟩ ⟨.refParam "q", [.range "Array<u64>" 0 0]⟩)] }

#eval expectEq "emptyBeside: rejections, premises, off-row answers, failing answers"
  (rejectionsOf emptyBeside, premisesHold emptyBeside, apartOffRowIn emptyBeside, apartFailing emptyBeside)
  ([], true, 0, [])
#eval expectEq "emptyBeside: exit and findings"
  ((checkRun emptyBeside).exit, (checkRun emptyBeside).findings.map fun (k, w) => s!"{k} at {w}")
  (some 0, [])
#eval expectEq "emptyBeside: the range after the assignment" (validAfter emptyBeside (1, 1) "r")
  (some (true, true))

/-! ### The `.apart` answers of the accepted cases

Every accepted transcribed case's `.apart` answers hold at each machine of
its run whose running frame is in the answer's function, the range's base
read too. The cases that list such an answer are named, so that the check
cannot pass with none to judge. -/

/-- The accepted cases with an `.apart` answer that does not hold at a
machine of its run whose running frame is in the answer's function. -/
def apartUnheld : List String :=
  acceptedRuns.filterMap fun (n, c, _) =>
    let bad := apartFailing c.low
    if bad.isEmpty then none else some s!"{n}: {bad}"

#eval expectNone "accepted cases with an `.apart` answer that does not hold in its function" apartUnheld
#eval expectEq "the accepted cases that list an `.apart` answer, with how many"
  ((acceptedRuns.filterMap fun (n, c, _) =>
    if apartAnswers c.low == 0 then none else some (n, apartAnswers c.low)))
  [("exchangeTransfer", 2), ("delegatePair", 2), ("writeThenRead", 2), ("narrowRowDelegate", 2)]

/-! ## A projection that outlives the target it was taken from [REF-1, REF-2]

`StaticValidityIsRefValid` and `FramesAgree`, with no patch: the code is the
lowering's. `x` enters the loop as a range of `other`, and the edges back
rebind it under `arr`, to `arr[0..2]` and to `arr[1..3][0..2]`, which selects
`arr[1..3]`: two static shapes that share only the range step `[ι0..ι1]` of
the head's identities [REF-1], so from the second round on the head describes
`x` under `arr` by a cover anchored at `arr[ι0..ι1]` with the target identity
of the head and `x`. `y = &x^[1].0` is formed before `x` is
rebound, so the edges back deliver it as that cover extended by the two
steps, under `x`'s identity. `y` had no location under `arr` at the head
before, and as first written the head added the location as it was delivered
(`contribute`), so that on the next arrival it still named `x`'s identity,
which then stood for the target `x` has on this arrival. The assignment
`x^[0] = ...` compared its suffix `[0]` with `y`'s `[1].0` as below one
target and kept `y` (`mayProperPrefix`). In the third iteration `x` is
`arr[1..3]` and `y` is `arr[1].0`, formed while `x` was `arr[0..2]`: the
assignment replaces `arr[1]`, a proper prefix of the place `y` selects. The
program was accepted, the facts the derivation lists holding at the nodes
that read them, and the trace ended `y` where the analysis held it valid. A
head now takes a delivered cover as the holder's own, at its anchor with the
holder's target identity and no suffix: of a root its holder does not hold
(`Loc.asOwn`), and of any root for a holder its loop may rebind
(`Loc.atHeader`) [REF-1]. `y` enters the assignment as a cover under `arr` of
its own identity, which a write under `x`'s identity may reach, so the
analysis ends `y` there and refuses its read at node 10 [REF-2]. -/

def outerOf (n : Nat) : Owned := strct [strct [u n], u n]

def staleTarget : Lowered :=
  { prog := [{
      locals := [("arr", "Array<Outer>", .own), ("other", "Array<Outer>", .own), ("spare", "Inner", .own),
        ("first", "bool", .own), ("a1", "bool", .own), ("a2", "bool", .own),
        ("x", "Range<Outer>", .ref), ("y", "Inner", .ref)],
      nodes := [
        nd [.init "arr" (.leaf (lit (full [outerOf 1, outerOf 2, outerOf 3])))] [1],
        nd [.init "other" (.leaf (lit (full [outerOf 4, outerOf 5])))] [2],
        nd [.init "spare" (.leaf (lit (strct [u 0])))] [3],
        nd [.init "first" (.leaf (lit (bool true)))] [4],
        nd [.init "a1" (.leaf (lit (bool true)))] [5],
        nd [.init "a2" (.leaf (lit (bool true)))] [6],
        nd [.formRange "x" (B "other") 0 2] [7],
        nd [.formRef "y" (B "spare")] [8],
        nd [.branch (B "a1")] [9, 19],
        nd [.assign (via "x" [.index "Range<Outer>" 0]) (.leaf (lit (outerOf 9))), .scopeExit []] [10],
        nd [.read (via "y")] [11],
        nd [.formRef "y" (via "x" [.index "Range<Outer>" 1, .field 0])] [12],
        nd [.branch (B "first")] [13, 15],
        nd [.formRange "x" (B "arr") 0 2] [14],
        nd [.assign (B "first") (.leaf (lit (bool false))), .scopeExit []] [] (some 8),
        nd [.formRange "x" (at_ "arr" [.range "Array<Outer>" 1 3]) 0 2] [16],
        nd [.branch (B "a2")] [17, 18],
        nd [.assign (B "a2") (.leaf (lit (bool false))), .scopeExit []] [] (some 8),
        nd [.assign (B "a1") (.leaf (lit (bool false))), .scopeExit []] [] (some 8),
        nd [.scopeExit [["arr", "other", "spare", "first", "a1", "a2", "x", "y"]]] [20],
        nd [retStatus 0] []] }],
    facts := [(0, .ne 0 1), (0, .le 0 2), (0, .leLen 2 (B "other")), (0, .leLen 2 (B "arr")),
      (0, .le 1 3), (0, .leLen 3 (B "arr")), (0, .leLen 2 (at_ "arr" [.range "Array<Outer>" 1 3]))] }

/-- The locations the analysis gives reference variable `x` on entry to node
`j` of function 0. -/
def locationsAt (L : Lowered) (j : Nat) (x : String) : List (Loc T) :=
  match L.prog[0]? with
  | some b =>
    match ((analyzeBody cells (L.pr 0) b).pass.ins[j]?).bind id with
    | some a => ((a.holders.find? (·.name == x)).map (·.targets)).getD []
    | none => []
  | none => []

#eval expectEq "stale target, rejections" (rejectionsOf staleTarget) ["REF-2 at node 10"]
#eval expectEq "stale target, premises missed" (premisesMissed staleTarget) []
/-- What the analysis gives `y` and `x` on entry to the assignment's node. -/
def staleY : List (Loc T) := locationsAt staleTarget 9 "y"
def staleX : List (Loc T) := locationsAt staleTarget 9 "x"

/-- Whether a location is a cover under binding `root`, with target identity
`t` and no suffix. -/
def ownCover (root : String) (t : Nat × String) : Loc T → Bool
  | .cover a t' s _ => a.root == .binding root && t' == t && s.isEmpty
  | .path _ => false

#eval expectEq s!"stale target, y at the assignment holds its own identity, of {repr staleY}"
  (staleY.any (ownCover "arr" (8, "y")),
   staleY.any fun l => match l with
     | .cover _ t _ _ => t == (8, "x")
     | .path _ => false) (true, false)
#eval expectEq s!"stale target, x at the assignment, of {repr staleX}"
  (staleX.any (ownCover "arr" (8, "x"))) true
#eval expectEq "stale target, exit" (checkRun staleTarget).exit (some 0)

/-! ## The release list before any pending release

Each run has one strand and no calls, facts, captured symbols, constants
or shared objects. The row ending in the scope exit must succeed even when
a later pending release cannot run. -/

/-- One live owner listed twice at the exit. -/
def repeatedExit : Lowered :=
  { prog := [{
      locals := [("x", "Box<u64>", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (boxed (u 1))))] [1],
        nd [.scopeExit [["x", "x"]]] [2],
        nd [retStatus 0] []] }] }

/-- The same field listed twice in the complement of a destructuring. -/
def repeatedCover : Lowered :=
  { prog := [{
      locals := [("x", "Outer", .own), ("a", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.destructure (mv (B "x")) [("a", 1)] [0, 0], .scopeExit []] [2],
        nd [.scopeExit [["x", "a"]]] [3],
        nd [retStatus 0] []] }] }

/-- The move leaves the sibling and shell to release. A whole assignment
reuses the shell's binding before the same row exits its scope. -/
def reusedShell : Lowered :=
  { prog := [{
      locals := [("o", "Outer", .own), ("i", "Inner", .own)],
      nodes := [
        nd [.init "o" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.init "i" (.leaf (mv (at_ "o" [.field 0]))),
          .assign (B "o") (.leaf (lit (strct [strct [u 3], u 4]))), .scopeExit [["o"]]] [2],
        nd [.scopeExit [["i"]]] [3],
        nd [retStatus 0] []] }] }

/-- `o` initialized to `written`, then `i = move o.0` in the same node, so
the owner is dead at the row's end. -/
def siblingThenMove (written : Owned) : Lowered :=
  { prog := [{
      locals := [("o", "Outer", .own), ("i", "Inner", .own)],
      nodes := [
        nd [.init "o" (.leaf (lit written)),
          .init "i" (.leaf (mv (at_ "o" [.field 0]))), .scopeExit []] [1],
        nd [.scopeExit [["o", "i"]]] [2],
        nd [retStatus 0] []] }] }

/-- As in missingField, the initializer omits the sibling. This time the
same node consumes the field, so its owner is dead at the row's end. -/
def missingSibling : Lowered := siblingThenMove (strct [strct [u 1]])

/-- Its typed twin, whose initializer has the sibling. -/
def siblingKept : Lowered := siblingThenMove (strct [strct [u 1], u 2])

#guard premisesHold repeatedExit
#guard realizedThroughout (checkRun repeatedExit)
#guard releasedAt repeatedExit (0, 1) == [Place.binding oneAct "x", Place.binding oneAct "x"]
#guard !releasesEmptyPlace repeatedExit (0, 1)
#guard premisesHold repeatedCover
#guard realizedThroughout (checkRun repeatedCover)
#guard releasedAt repeatedCover (0, 1) == List.replicate 2 (Place.binding oneAct (coverName 0 0))
#guard !releasesEmptyPlace repeatedCover (0, 1)
-- The source permits reinitialization, but this graph overwrites the
-- owner before cleanup. Keep the raw row and its duplicate releases below.
#guard
  (let L := reusedShell
   accepted cells L.pr L.prog && programArgsApart cells L.pr L.prog &&
     (premisesMissed L).isEmpty && L.prog.all (·.edgesFormed) &&
     scopesClosed cells L.pr L.prog && resultsLandDead cells L.pr L.prog &&
     rowsOnRefParams L.prog && L.prog.all (·.atomicsFormed))
#guard !programFormed cells reusedShell.pr reusedShell.prog
#guard unformedNodes reusedShell == [(0, 1)]
#guard realizedThroughout (checkRun reusedShell)
#guard releasedAt reusedShell (0, 1) ==
  [(Place.binding oneAct "o").below [1], Place.binding oneAct "o", Place.binding oneAct "o"]
#guard !releasesEmptyPlace reusedShell (0, 1)
-- Event typing refuses the initializer of no `Outer` shape (`srcTyped`), the
-- one premise the program misses; its run still releases the missing sibling.
#guard missesOnly missingSibling ["callsTyped"] && untypedEvents missingSibling == [(0, 0, 0)]
#guard realizedThroughout (checkRun missingSibling)
#guard releasedAt missingSibling (0, 0) == [(Place.binding oneAct "o").below [1], Place.binding oneAct "o"]
#guard releasesEmptyPlace missingSibling (0, 0)
#guard premisesHold siblingKept && realizedThroughout (checkRun siblingKept)
#guard !releasesEmptyPlace siblingKept (0, 0)

/-! ## A bounded subscript of a fitting value

The cells below have injective maps (identity or successor), and no segment
type. A single strand initializes w and reads offset zero. The only positive
query is at the read. There are no captures, calls, constants or objects. -/

/-- A window whose offset map skips slot zero, and a struct with three
word fields where a storage descriptor would have its length, capacity and
head. -/
def offsetCells : TypeCells T :=
  { cells with
    fields := fun t => if t == "Triple" then ["u64", "u64", "u64"] else cells.fields t
    subscript := fun t =>
      { reads := false, injective := true, slot := fun _ _ i => if t == "Slots<u64>" then i + 1 else i }
    segmented := fun _ => false }

/-- Check the program and the two rows with the same cells. The ordinary
fixture lowering reads slot zero, so supply the read of the cell's slot. -/
def offsetRead (tc : TypeCells T) (t : T) (v : Owned) (slot : Nat) (empty : Bool) (typed : Bool := true) : Bool :=
  let p := at_ "w" [.index t 0]
  let b : Body T := {
    locals := [("w", t, .own)]
    nodes := [
      nd [.init "w" (.leaf (lit v))] [1],
      nd [.read p] [2],
      nd [.scopeExit [["w"]]] [3],
      nd [retStatus 0] []] }
  let q := (Place.binding oneAct "w").below [Layout.slots, slot]
  let L : Lowered := { prog := [b], patch := [((0, 1), fun _ => .read q fun _ => .finish (.goto (0, 2)))] }
  let bound : Query T := .ltLen 0 (B "w")
  let pr := fun (_ : Nat) (j : Nat) (a : Query T) => j == 1 && a == bound
  accepted tc pr L.prog && programFormed tc pr L.prog && programArgsApart tc pr L.prog &&
    (callsTyped tc L.prog == typed) && tailArgsFromParams tc pr L.prog && rowsCover tc pr L.prog &&
    writesFromRows L.prog && refArgsApart tc pr L.prog && namesFormed L.prog &&
    entryHasNoParameter L.prog && constantsHeld tc L.prog (Machine.start L).store &&
    fitsTy tc t v && boundedIn (pr 0 1) p && variantsProved (pr 0 1) p && (stepsTyped tc b p == typed) && !namesPart p &&
    ([0, 1].all fun j =>
      match stepAt L (0, j) with
      | some (m, f, res) =>
        stepRealizes tc Sym.own L.prog { node := some } pr 0 j m.store f.act (stepStoreBefore L m) ((rootFrame m).map (·.1.frames) |>.getD []) res &&
          (j == 0 || (bound.holds tc Sym.own m.store f.act &&
            (resolvePlace tc b Sym.own m.store f.act p).any (fun s => s.places == [q]) &&
            (!m.store.holds q) == empty &&
            (match res with | .stuck _ => empty | .ok .. => !empty)))
      | none => false)

#guard offsetRead cells "Slots<u64>" (full [u 1]) 0 false
#guard offsetRead offsetCells "Slots<u64>" (storage 1 1 0 [none]) 1 true

-- Only the fields of Triple differ from the ordinary cells. The row still
-- gets stuck independently of the two typing checks.
def tripleCells : TypeCells T := { cells with fields := offsetCells.fields }

#guard offsetRead offsetCells "Triple" (strct [u 1, u 1, u 0]) 0 true false
#guard offsetRead tripleCells "Triple" (strct [u 1, u 1, u 0]) 0 true false

example : ¬ LawfulCells offsetCells := by
  intro h
  have bad := h.slot_lt "Slots<u64>" (by decide) 0 1 0 (by decide)
  exact (by decide : ¬ (offsetCells.subscript "Slots<u64>").slot 0 1 0 < 1) bad

def tripleRange : Body T := {
  locals := [("w", "Triple", .own), ("r", "Triple", .ref)]
  nodes := [nd [.formRange "r" (B "w") 0 1] []] }

#guard !callsTyped tripleCells [tripleRange]

/-! ## Selecting from a page and taking the last slot -/

def pagePath (next : StepR T) : RPlace T :=
  at_ "w" [.page "Paged<u64>" 0, next]

def pageRead (next : StepR T) : Lowered :=
  { prog := [{
      locals := [("w", "Paged<u64>", .own)]
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 7])))] [1],
        nd [.read (pagePath next)] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] }] }

/-- The first page holds the initialized slot. An element index reaches
it, but another page selection has no descriptor to read. -/
def pageSelection (next : StepR T) (element : Bool) : Bool :=
  let L := pageRead next
  match L.prog[0]?, stepAt L (0, 1) with
  | some b, some (m, f, res) =>
    let q := (Place.binding f.act "w").below [Layout.slots, 0]
    let page := at_ "w" [.page "Paged<u64>" 0]
    selPlaces cells Sym.own m.store f.act page == [q] && m.store.holds q &&
      match resolvePlace cells b Sym.own m.store f.act (pagePath next), res with
      | some (.one p), .ok _ _ _ => element && p == q
      | none, .stuck _ => !element
      | _, _ => false
  | _, _ => false

#guard pageSelection (.index "Range<u64>" 0) true
#guard pageSelection (.page "Paged<u64>" 0) false
#guard premisesHold (pageRead (.index "Range<u64>" 0))
#guard missesOnly (pageRead (.page "Paged<u64>" 0)) ["callsTyped"]

def pagePathBody : Body T := { locals := [("w", "Paged<u64>", .own)] }

#guard stepsTyped cells pagePathBody (pagePath (.index "Range<u64>" 0))
#guard !stepsTyped cells pagePathBody (pagePath (.page "Paged<u64>" 0))
#guard !stepsTyped cells pagePathBody (at_ "w" [.range "Paged<u64>" 0 1, .page "Paged<u64>" 0])

-- The storage tag can agree even when the base lacks that selector.
def slotsBody : Body T := { locals := [("w", "Slots<u64>", .own)] }

#guard !stepsTyped cells slotsBody (at_ "w" [.page "Slots<u64>" 0])
#guard !stepsTyped cells slotsBody (at_ "w" [.segment "Slots<u64>" 0])
#guard !stepsTyped cells slotsBody (at_ "w" [.segAll "Slots<u64>"])
#guard stepsTyped segCells slotsBody (at_ "w" [.segment "Slots<u64>" 0, .index "Range<u64>" 0])
#guard stepsTyped segCells slotsBody (at_ "w" [.segAll "Slots<u64>"])
#guard !stepsTyped segCells slotsBody (at_ "w" [.segAll "Slots<u64>", .segment "Slots<u64>" 0])

def popBody (t : T) (p : RPlace T := B "w") : Body T :=
  { locals := [("w", t, .own), ("x", "u64", .own)]
    nodes := [nd [.pop p "x"] []] }

/-- The same three descriptor words in a struct and a window. Only
the window has the slot the lowered row tries to consume. -/
def popResult (t : T) (v : Owned) (occupied : Bool) : Bool :=
  let b := { popBody t with nodes := [
    nd [.init "w" (.leaf (lit v))] [1],
    nd [.pop (B "w") "x"] [2],
    nd [.scopeExit [["w", "x"]]] [3],
    nd [retStatus 0] []] }
  let L : Lowered := { prog := [b] }
  fitsTy tripleCells t v && accepted tripleCells L.pr L.prog &&
    match stepAt L (0, 1) with
    | some (m, f, res) =>
      let w := Place.binding f.act "w"
      let slot := w.below [Layout.slots, 0]
      selPlaces tripleCells Sym.own m.store f.act (at_ "w" [.part t .last]) == [slot] &&
        m.store.holds slot == occupied &&
        match res with
        | .stuck _ => !occupied
        | .ok s _ _ => occupied && !s.holds slot && wordAt s w Layout.len == some 0 &&
          (s.root? (.binding f.act "x")).any (fun h => natOf h == 7)
    | none => false

#guard popResult "Slots<u64>" (full [u 7]) true
#guard popResult "Triple" (strct [u 1, u 1, u 0]) false
#guard callsTyped tripleCells [popBody "Slots<u64>"]
#guard callsTyped tripleCells [popBody "Ring<u64>"]
#guard callsTyped tripleCells [popBody "Paged<u64>"]
#guard callsTyped tripleCells [{ popBody "Slots<u64>" (at_ "w" [.deref]) with
  locals := [("w", "Slots<u64>", .ref), ("x", "u64", .own)] }]
#guard !callsTyped tripleCells [popBody "Triple"]
#guard !callsTyped tripleCells [popBody "Array<u64>"]
#guard !callsTyped tripleCells [popBody "Slots<u64>" (at_ "w" [.deref])]
#guard !callsTyped tripleCells [popBody "Paged<u64>" (at_ "w" [.page "Paged<u64>" 0])]

/-! ## Descriptors reached through a reference [TYPE-7, REF-4] -/

def firstPage : RPlace T := at_ "w" [.page "Paged<u64>" 0]

/-- Bind either the storage or its first page, then use the binding. -/
def pageLocal (p : RPlace T) (t : T) (useRef : Ev T) : Lowered :=
  { prog := [{
      locals := [("w", "Paged<u64>", .own), ("r", t, .ref), ("x", "u64", .own)]
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 7])))] [1],
        nd [.formRef "r" p] [2],
        nd [useRef] [3],
        nd [.scopeExit [["w", "r", "x"]]] [4],
        nd [retStatus 0] []] }] }

def pageAgain : Ev T := .read (via "r" [.page "Paged<u64>" 0, .index "Range<u64>" 0])
def pageTake : Ev T := .pop (via "r") "x"

/-- Inspect the binding and its next use. Both formations refer to the
same storage. Only the whole storage supports another page or a take. -/
def pageUse (whole : Bool) (e : Ev T) : Bool :=
  let L := pageLocal (if whole then B "w" else firstPage) "Paged<u64>" e
  match L.prog[0]?, stepAt L (0, 2) with
  | some b, some (m, f, res) =>
    let w := Place.binding f.act "w"
    let q := w.below [Layout.slots, 0]
    let sel := fun s => resolvePlace cells b Sym.own m.store f.act (via "r" [s])
    m.store.holds q &&
      match resolvePlace cells b Sym.own m.store f.act (via "r"), res with
      | some (.one p), .ok .. => whole && p == w
      | some (.elems p es), .stuck _ => !whole && p == w && es == [q] &&
        (sel (.page "Paged<u64>" 0)).isNone && (sel (.part "Paged<u64>" .last)).isNone
      | _, _ => false
  | _, _ => false

#guard pageUse true pageAgain && pageUse true pageTake
#guard pageUse false pageAgain && pageUse false pageTake
#guard callsTyped cells (pageLocal (B "w") "Paged<u64>" pageAgain).prog
#guard callsTyped cells (pageLocal (B "w") "Paged<u64>" pageTake).prog
#guard !callsTyped cells (pageLocal firstPage "Paged<u64>" pageAgain).prog
#guard !callsTyped cells (pageLocal firstPage "Paged<u64>" pageTake).prog

/-- A reference to a window's part `next` or `free`. Typing admits it with
the element's type alone (`callsTyped`). The judgment refuses it: a place that
names a window's part is no program's to reference [TYPE-10], which
`formationRejection` raises through `accessRejection`. -/
def partLocal (t : T) (part : WinPart) : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("r", t, .ref)]
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 7])))] [1],
        nd [.formRef "r" (at_ "w" [.part "Slots<u64>" part])] [2],
        nd [.scopeExit [["w", "r"]]] [3],
        nd [retStatus 0] []] }] }

#guard [WinPart.next, .free].all fun part =>
  callsTyped cells (partLocal "u64" part).prog &&
  ["bool", "Slots<u64>", "Ring<u64>", "Paged<u64>", "Range<u64>", "Array<u64>"].all fun t =>
    !callsTyped cells (partLocal t part).prog

/-- A window of one filled slot and one spare slot, so that its part `next`
and its part `free` each select a slot. -/
def spareWindow : Owned :=
  .agg false 0 (Parts.ofList [some (u 1), some (u 2), some (u 0),
    some (.agg false 0 (Parts.ofList [some (u 7), none]))])

/-- A reference `r` to the window's part `part`, then the end take of the
window, then a read through `r`. -/
def partAcrossTake (part : WinPart) : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("r", "u64", .ref), ("x", "u64", .own)]
      nodes := [
        nd [.init "w" (.leaf (lit spareWindow))] [1],
        nd [.formRef "r" (at_ "w" [.part "Slots<u64>" part])] [2],
        nd [.pop (B "w") "x"] [3],
        nd [.read (via "r")] [4],
        nd [.scopeExit [["w", "r", "x"]]] [5],
        nd [retStatus 0] []] }] }

-- The judgment refuses the formation of the reference to the part, and the
-- read through it after the end take.
#guard [WinPart.next, .free].all fun part =>
  fitsTy cells "Slots<u64>" spareWindow && callsTyped cells (partAcrossTake part).prog &&
    rejectionsOf (partAcrossTake part) == ["TYPE-10 at node 1", "REF-2 at node 3"] &&
    !premisesHold (partAcrossTake part)

/-- `r = &w[i..i]` is valid before an end take of the same window. A
later read of `r`'s length requires a new reference [OP-10, REF-2]. -/
private def emptyRangeAcrossTake (i : Sym) : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own), ("r", "Range<u64>", .ref), ("x", "u64", .own)]
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 7])))] [1],
        nd [.formRange "r" (B "w") i i] [2],
        nd [.pop (B "w") "x"] [3],
        nd [.read (via "r" [.measure Layout.len])] [4],
        nd [.scopeExit [["w", "r", "x"]]] [5],
        nd [retStatus 0] []] }],
    facts := [(0, .le i i)], nodeFacts := [((0, 1), .leLen i (B "w"))] }

#guard ([0, 1] : List Sym).all fun i =>
  let L := emptyRangeAcrossTake i
  callsTyped cells L.prog && validAt L 0 2 "r" &&
    rejectionsOf L == ["REF-2 at node 3"] && !validAt L 0 3 "r"

/-- A reference to the whole paged window survives the end take. After
the slot is emptied, the length write is still to come [OP-10]. -/
def wholeDuringTake : Option (Bool × Bool) := do
  let L := pageLocal (B "w") "Paged<u64>" pageTake
  let pt := (0, 2)
  let (m, f, .ok s es _) ← stepAt L pt | none
  let (st, _) ← rootFrame m
  let .ok mid prior _ := execRow st.reach (Row.beforeAccess pt 5 (L.rowAt pt f.act)) m.store [] | none
  let b ← L.prog[0]?
  let r := Root.binding f.act "r"
  let w := Place.binding f.act "w"
  let q := w.below [Layout.slots, 0]
  guard (m.store.holds q && !mid.holds q && mid.placeExists q &&
    heldTargets mid r == [w] && heldTargets s r == [w] &&
    refValid (m.afterRow st.id mid prior).trace r && refValid (m.afterRow st.id s es).trace r)
  return (heldFits cells mid [] b "r" (.ref w), heldFits cells s [] b "r" (.ref w))

#guard wholeDuringTake == some (false, true)
#guard (let L := pageLocal (B "w") "Paged<u64>" pageTake
        premisesHold L && realizedThroughout (checkRun L) && (checkUpdate L).isEmpty)

/-! ### The statements on a row's accesses (#923)

Each run below meets the program premises. The cases cover a write
through a loop-carried element reference (`coveredElement false false`), a
selection through a reference of the variant the scrutinee holds and of the
other (`armThenRead`), a reference to a whole window held across an end take
(`pageLocal … pageTake`), an in-place update of a referenced place and of one
initialized in its node (`updateUnderRef`, `updateAfterInit`), and a
reference parameter whose target is an empty window (`emptyWindows`). The
harness judges the statements on a row's accesses at every step that
realizes its node and agrees on entry (`rowFindings`); the accepted cases'
runs and the clean runs of `OwnershipTesting.lean` read them among their
findings. The wrong arm of `armThenRead eitherWord` fails the check of
the source at formation, before the row statements apply. `armSelection`
checks the mismatch in the underlying execution separately. -/

/-- The runs above, by name. -/
def rowStatementRuns : List (String × Lowered) :=
  [("coveredElement false false", coveredElement false false),
   ("armThenRead eitherWindow", armThenRead eitherWindow), ("armThenRead eitherWord", armThenRead eitherWord),
   ("pageLocal w pageTake", pageLocal (B "w") "Paged<u64>" pageTake), ("updateUnderRef", updateUnderRef),
   ("updateAfterInit", updateAfterInit), ("emptyWindows", emptyWindows)]

#eval expectEq "the runs with a finding of the statements on a row's accesses"
  (rowStatementRuns.filterMap fun (n, L) =>
    let fs := (checkRun L).rowStatements
    if fs.isEmpty then none else some (n, fs))
  []

def pageElement := pageLocal firstPage "Range<u64>" (.read (via "r" [.index "Range<u64>" 0]))
def pageSlice := pageLocal firstPage "Range<u64>" (.formRange "r" (via "r") 0 1)

#guard callsTyped cells pageElement.prog && (stepAt pageElement (0, 2)).any fun
  | (_, _, .ok ..) => true
  | _ => false
#guard callsTyped cells pageSlice.prog && rangeLenAfter pageSlice (0, 2) "r" == some 1
#guard !callsTyped cells (pageLocal (B "w") "Paged<u64>" (.formRange "r" (via "r") 0 1)).prog

-- Missing bounds prevent binding the run. Its later use has no target.
#guard callsTyped cells pagedRangeBound.low.prog
#eval expectEq "unproved run bounds and the subsequent read" (rejectionsOf pagedRangeBound.low)
  ["REF-4 at node 0", "REF-2 at node 1"]

def pageParam (t : T) : Body T :=
  { params := [("r", t, .ref)], row := [⟨.reads, ⟨"r", []⟩⟩] }

def pageCall (p : RPlace T) (t : T) : Bool :=
  callsTyped cells [{ pagePathBody with nodes := [nd [.call 1 [.ref p] [] none false] []] }, pageParam t]

#guard pageCall (B "w") "Paged<u64>" && pageCall firstPage "Range<u64>"
#guard !pageCall firstPage "Paged<u64>"
#guard !pageCall firstPage "Slots<u64>"
#guard pageCall (at_ "w" [.range "Paged<u64>" 0 1]) "Run<u64>"
#guard !pageCall (at_ "w" [.range "Paged<u64>" 0 1]) "Paged<u64>"

def pageRoot : Place := ⟨.constant "W", []⟩
def heldPage : Held := .range pageRoot.run [pageRoot.below [Layout.slots, 0]]

def pageStore (h : Held) : Store :=
  { roots := [(pageRoot.root, .owned (full [u 7])), (.binding oneAct "r", h),
      (.binding oneAct (entryName "r"), h)]
    acts := [oneAct] }

-- Check the frame and entry target independently of formation.
#guard heldFits cells (pageStore heldPage) [] (pageParam "Range<u64>") "r" heldPage
#guard !heldFits cells (pageStore heldPage) [] (pageParam "Paged<u64>") "r" heldPage
#guard entryTargetsFit cells (pageStore (.ref pageRoot)) (pageParam "Paged<u64>") oneAct []
#guard entryTargetsFit cells (pageStore heldPage) (pageParam "Range<u64>") oneAct []
#guard !entryTargetsFit cells (pageStore heldPage) (pageParam "Paged<u64>") oneAct []
#guard !entryTargetsFit cells (pageStore (.range pageRoot.run [])) (pageParam "Slots<u64>") oneAct []
#guard !entryTargetsFit { cells with window := fun _ => false } (pageStore heldPage)
  (pageParam "Paged<u64>") oneAct []
#guard !entryTargetsFit { segCells with window := fun _ => false } (pageStore heldPage)
  (pageParam "Slots<u64>") oneAct []

/-- A cover contains the storage and its page. Passing the covered
reference still has to respect the parameter's kind. -/
def coveredArg (t : T) (held arg : Held) : Bool :=
  let c := ctxAt cells (fun _ _ => false) (pageParam t) 0
  let a : AState T := { holders := [{ name := "r", targets := [.cover ⟨.constant "W", []⟩ (0, "r") [] false] }] }
  let st := pageStore held
  argsMatch c Sym.own st oneAct a [t] [.ref (via "r")] [arg]

#guard coveredArg "Paged<u64>" (.ref pageRoot) (.ref pageRoot)
#guard coveredArg "Range<u64>" heldPage heldPage
#guard !coveredArg "Paged<u64>" (.ref pageRoot) heldPage
-- Isolate the kind and the selection checks under the same cover.
#guard !coveredArg "Paged<u64>" heldPage heldPage
#guard !coveredArg "Range<u64>" heldPage (.ref pageRoot)

/-- Reaching through an ordinary parameter binding uses its held reference.
The internal entry target instead needs the parameter's row entry. -/
def entrySlotBody : Body T := { params := [("r", "Range<u64>", .ref)] }

#guard stepsTyped cells entrySlotBody (via "r" [.index "Range<u64>" 0])
#guard !stepsTyped cells entrySlotBody (paramAt 0)
#guard stepsTyped cells { entrySlotBody with row := [⟨.reads, ⟨"r", []⟩⟩] } (paramAt 0)
#guard !stepsTyped cells { locals := [("w", "Slots<u64>", .own)] }
  (at_ "w" [.deref, .index "Slots<u64>" 0])

/-- An entry target fits the ring parameter even when an earlier owned
parameter of the same name supplies the type returned by `placeTy`. -/
def entryRingBody (owner : String) : Body T :=
  { params := [(owner, "Slots<u64>", .own), ("r", "Ring<u64>", .ref)]
    row := [⟨.reads, ⟨"r", []⟩⟩] }

def entryRingStore : Store :=
  { roots := [(.constant "W", .owned ringHeadOne),
      (.binding oneAct (entryName "r"), .ref ⟨.constant "W", []⟩),
      (.binding oneAct "r", .owned (full [u 2]))]
    acts := [oneAct] }

def entryIndex (tag : T) : RPlace T := ⟨.refParam "r", [.index tag 0]⟩

#guard !namesFormed [entryRingBody "r"]
#guard namesFormed [entryRingBody "other"]
#guard (entryRingBody "r").placeTy cells ⟨.refParam "r", []⟩ == some "Slots<u64>"
#guard fitsIn cells entryRingStore (entryRingBody "r") oneAct [] { live := ["r"] }
#guard (selPlaces cells Sym.own entryRingStore oneAct (entryIndex "Slots<u64>")).any
  fun q => !entryRingStore.holds q
#guard (selPlaces cells Sym.own entryRingStore oneAct (entryIndex "Ring<u64>")).any entryRingStore.holds
#guard !stepsTyped cells (entryRingBody "r") (entryIndex "Slots<u64>")
#guard stepsTyped cells (entryRingBody "other") (entryIndex "Ring<u64>")

/-! ## A result destination on a self-tail transfer

The call captures its arguments and never returns into x. Its successor
is the transfer. The exit is in the row of the call. Nothing writes x, so
after the call x is live without a value, and typing refuses the call: a
self-tail call returns to its function's caller and names no destination
[FN-10]. Realization alone does not see it, and the exit releases an empty
place. -/

def tailDestination : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own)], result := some "u64",
      nodes := [
        nd [.call 0 [] [] (some "x") true, .scopeExit [["x"]]] [1],
        nd [.transfer 0 0] []] }] }

#guard !premisesHold tailDestination
#guard !callsTyped cells tailDestination.prog
#guard tailCallsTransfer tailDestination.prog
#guard realizedThroughout (checkRun tailDestination)
#guard releasedAt tailDestination (0, 0) == [Place.binding oneAct "x"]
#guard releasesEmptyPlace tailDestination (0, 0)

/-! ## A rebinding and a slice in one row

The first element is common to the old and new ranges. The second belongs
only to the new range. Both slices read the binding written earlier in the
row [REF-1, REF-4]. -/

def sliceAfterRebind (hi : Nat) : Lowered :=
  { prog := [{
      locals := [("a", "Array<u64>", .own), ("r", "Range<u64>", .ref), ("s", "Range<u64>", .ref)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.formRange "r" (B "a") 0 1] [2],
        nd [.formRange "r" (B "a") 0 2, .formRange "s" (via "r") 0 hi] [3],
        nd [.scopeExit [["a", "r", "s"]]] [4],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 1), (0, .le 0 2), (0, .leLen 1 (B "a")), (0, .leLen 2 (B "a")),
      (0, .leLen hi (at_ "a" [.range "Array<u64>" 0 2]))] }

#guard premisesHold (sliceAfterRebind 1)
#guard factsHoldAt (sliceAfterRebind 1) (· == 2)
#guard rangeLenAfter (sliceAfterRebind 1) (0, 2) "s" == some 1
#guard firstUnrealized (sliceAfterRebind 1) == none
#guard premisesHold (sliceAfterRebind 2)
#guard factsHoldAt (sliceAfterRebind 2) (· == 2)
#guard rangeLenAfter (sliceAfterRebind 2) (0, 2) "s" == some 2
#guard firstUnrealized (sliceAfterRebind 2) == none

/-- The same change of length through a reference to a storage. The
loop joins the two fields in p. At node 4, r changes from the longer
array to the shorter one before the empty slice is formed. The slice is of
what r holds after the change, `p^`, so the judgment asks the bound of `p^`,
which holds at entry only up to one element. The bound of the entry `r^`, two
elements, holds as well and authorizes no slice [REF-4]. -/
private def sliceAfterArrayChange (endAt : Nat) : Lowered :=
  { prog := [{
      locals := [("a", "ArrayPair", .own), ("more", "bool", .own), ("p", "Array<u64>", .ref),
        ("r", "Array<u64>", .ref), ("s", "Range<u64>", .ref)],
      nodes := [
        nd [.init "a" (.agg false 0 [lit (full [u 1, u 2]), lit (full [u 3])])] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "p" (at_ "a" [.field 1]), .formRef "r" (at_ "a" [.field 0])] [3],
        nd [.branch (B "more")] [4, 7],
        nd [.formRef "r" (via "p"), .formRange "s" (via "r") endAt endAt] [5],
        nd [.formRef "p" (at_ "a" [.field 0])] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["a", "more", "p", "r", "s"]]] [8],
        nd [retStatus 0] []] }],
    facts := [(0, .le endAt endAt)],
    nodeFacts := [((0, 4), .leLen endAt (via "r"))] ++
      (if endAt ≤ 1 then [((0, 4), .leLen endAt (via "p"))] else []) }

/-- The judgment refuses exactly the slices whose formation fails, so the
premises read beside acceptance, and the verdict, are checked apart. -/
private def checkShortenedSlice (L : Lowered) (cover label : String) (count : Nat)
    (errors : List String) : IO Unit := do
  let run := checkRun L
  expectEq (label ++ " premises, verdict, cover, facts and exit")
    (premisesBesideAcceptance L, accepted cells L.pr L.prog, coveredAt L 0 4 cover,
      factsHoldAt L (fun _ => true), run.exit)
    (true, errors.isEmpty, true, true, some 0)
  let some (m, f, .ok store _ _) := stepAt L (0, 4)
    | throw (IO.userError "missing slice after shortening")
  let some (c, a, node) := nodeAt? cells L.prog L.pr 0 4
    | throw (IO.userError "missing shortening node")
  let val := ownAt L (0, 4)
  let captures := nodeCaptures c val f.act (stepStoreBefore L m) a node.evs
  expectEq (label ++ " formation and first unrealized step")
    (boundRefsHeld cells val m.store f.act store captures, (run.of "realizes").head?)
    (errors.isEmpty, errors.head?)
  let some (.range _ ss) := store.root? (.binding f.act "s")
    | throw (IO.userError "missing slice")
  expectEq (label ++ " incoming, source and resulting lengths")
    (lenOf cells val m.store f.act (via "r"), lenOf cells val store f.act (via "r"), ss.length)
    (some 2, some 1, count)
  expectEq label run.findings (errors.map fun e => ("realizes", e))

-- The same upper bound on r would be false at the next node.
#guard
  let L := sliceAfterArrayChange 2
  let q := Query.leLen 2 (via "r")
  let bad := { L with nodeFacts := ((0, 5), q) :: L.nodeFacts }
  L.pr 0 4 q && !L.pr 0 5 q && !factsHoldAt bad (· == 5)

#eval checkShortenedSlice (sliceAfterArrayChange 1) "p" "empty at array end" 0 []
#eval checkShortenedSlice (sliceAfterArrayChange 2) "p" "empty past array end" 0
  ["function 0 node 4: what it leaves"]

/-- The loop joins the two fields of a in s. At node 4, r initially names
the two-element c. It is rebound to s^ before an empty slice or page is
formed. An exchange of s^ with b replaces the descriptor at a.0 [OP-11]. The
entry fact names the storage that has two elements at entry. The formation
must use the value that r names after the preceding events [REF-4]. -/
private def sliceWithSwap (grow page : Bool) (prior later next : List (Ev T))
    (lo : Nat := 2) : Lowered :=
  let short := full [u 1]
  let long := full [u 2, u 3]
  let t := if page then "Paged<u64>" else "Array<u64>"
  let pair := if page then "PagedPair" else "ArrayPair"
  let form : Ev T := if page then .formRef "z" (via "r" [.page t 0])
                     else .formRange "z" (via "r") lo 2
  { prog := [{
      locals := [("a", pair, .own), ("b", t, .own), ("c", t, .own), ("more", "bool", .own),
        ("s", t, .ref), ("r", t, .ref), ("z", "Range<u64>", .ref)],
      nodes := [
        nd [.init "a" (.agg false 0 [lit (if grow then short else long), lit long]),
            .init "b" (.leaf (lit (if grow then long else short))), .init "c" (.leaf (lit long))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "s" (at_ "a" [.field 0]), .formRef "r" (B "c")] [3],
        nd [.branch (B "more")] [4, 7],
        nd (prior ++ [.formRef "r" (via "s"), form] ++ later) [5],
        nd (next ++ [.formRef "s" (at_ "a" [.field 1])]) [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["a", "b", "c", "more", "s", "r", "z"]]] [8],
        nd [retStatus 0] []] }],
    facts := if page then [] else [(0, .le lo 2)],
    nodeFacts := [((0, 4), if page then .ltPageCount t 0 (B "b")
      else .leLen 2 (if grow then B "b" else via "s"))] }

private def exchangeField : Ev T := .swap (via "s") (B "b")

private def checkSliceWithSwap (label : String) (grow page : Bool) (prior later : List (Ev T))
    (formationLen finalLen : Nat) (legal : Bool) (next : List (Ev T) := []) (lo : Nat := 2) : IO Unit := do
  let L := sliceWithSwap grow page prior later next lo
  let run := checkRun L
  expectEq (label ++ " premises, verdict, cover, facts and exit")
    (premisesBesideAcceptance L, accepted cells L.pr L.prog, coveredAt L 0 4 "s",
      factsHoldAt L (fun _ => true), run.exit)
    (true, legal, true, true, some 0)
  expectEq (label ++ " static rejection") (rejectionsOf L)
    (if legal then [] else ["REF-4 at node 4"])
  let some (m, f, .ok store rows _) := stepAt L (0, 4)
    | throw (IO.userError "missing exchange and formation")
  let some (.range q es) := store.root? (.binding f.act "z")
    | throw (IO.userError "missing selection after rebinding")
  let field := (Place.binding f.act "a").below [0]
  let val := ownAt L (0, 4)
  let some (ctx, state, _) := nodeAt? cells L.prog L.pr 0 4
    | throw (IO.userError "missing exchange node")
  let before := stepStoreBefore L m
  let earlier := capturesThrough ctx val f.act before state (prior ++ [.formRef "r" (via "s")])
  let some atFormation := before earlier.accesses
    | throw (IO.userError "missing formation store")
  expectEq (label ++ " entry lengths, formation length, final length and captured base")
    (lenOf cells val m.store f.act (via "r"), lenOf cells val m.store f.act (via "s"),
      lenOf cells val atFormation f.act (via "r"),
      lenOf cells val store f.act (via "r"), q == field)
    (some 2, some (if grow then 1 else 2), some formationLen, some finalLen, true)
  if page then
    let readLen := (RowEvent.accesses rows).any fun a =>
      a.kind == .read && a.place == field.below [Layout.len]
    let some (c, a, node) := nodeAt? cells L.prog L.pr 0 4
      | throw (IO.userError "missing exchange node")
    let base := Kernel.pageBaseLen c val f.act (stepStoreBefore L m) a node.evs (via "r")
    expectEq (label ++ " page read, extent, and base and length at formation")
      (readLen, es.length, base == some (field, finalLen))
      (true, finalLen, true)
  else
    expectEq (label ++ " captured length") es.length (2 - lo)
  if lo == 1 then
    expectEq (label ++ " captured reference validity") (validAt L 0 5 "z") true
  expectEq label run.findings
    (if legal then [] else [("realizes", "function 0 node 4: what it leaves")])

#eval checkSliceWithSwap "empty at new end" true false [exchangeField] [] 2 2 true
#eval checkSliceWithSwap "empty past new end" false false [exchangeField] [] 1 1 false
#eval checkSliceWithSwap "empty at old end" false false [] [exchangeField] 2 1 true
#eval checkSliceWithSwap "empty past old end" true false [] [exchangeField] 1 2 false
#eval checkSliceWithSwap "shorter between exchanges" false false [exchangeField] [exchangeField] 1 2 false
#eval checkSliceWithSwap "second exchange in next row" true false [exchangeField] [] 2 2 true [exchangeField]
#eval checkSliceWithSwap "earlier independent exchange" false false [.swap (B "b") (B "c")] [] 2 2 true
#eval checkSliceWithSwap "later independent exchange" true false [exchangeField]
  [.swap (B "b") (B "c")] 2 2 true [] 1
#eval checkSliceWithSwap "page after exchange" true true [exchangeField] [] 2 2 true

/-- The loop joins a.0 and a.1 in s. Only the first iteration runs.
The exchange replaces a full ring at a.0 by one with head 1 and length 1.
The entry bound on s^ no longer suffices for the subscript [OP-4, WIN-1]. -/
private def indexAfterSwap (n i : Nat) : Lowered :=
  { prog := [{
      locals := [("a", "RingPair", .own), ("b", "Ring<u64>", .own), ("more", "bool", .own),
        ("s", "Ring<u64>", .ref), ("z", "u64", .ref)],
      nodes := [
        nd [.init "a" (.agg false 0 [lit (full ((List.range n).map u)), lit ringTwo]),
            .init "b" (.leaf (lit ringHeadOne))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "s" (at_ "a" [.field 0])] [3],
        nd [.branch (B "more")] [4, 7],
        nd [exchangeField, .formRef "z" (via "s" [.index "Ring<u64>" i])] [5],
        nd [.formRef "s" (at_ "a" [.field 1])] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["a", "b", "more", "s", "z"]]] [8],
        nd [retStatus 0] []] }],
    nodeFacts := [((0, 4), .ltLen i (if i == 0 then B "b" else via "s"))] }

private def checkIndexAfterSwap (label : String) (n i slot : Nat) (legal : Bool) : IO Unit := do
  let L := indexAfterSwap n i
  let run := checkRun L
  expectEq (label ++ " premises, cover, facts and exit")
    (premisesBesideAcceptance L, coveredAt L 0 4 "s", factsHoldAt L (fun _ => true), run.exit)
    (true, true, true, some 0)
  expectEq (label ++ " entry facts and static rejection")
    (L.pr 0 4 (.ltLen i (B "b")), L.pr 0 4 (.ltLen i (via "s")), rejectionsOf L)
    (legal, !legal, if legal then [] else ["OP-4 at node 4"])
  let some (m, f, .ok store rows _) := stepAt L (0, 4)
    | throw (IO.userError "missing ring exchange")
  let some (.ref p) := store.root? (.binding f.act "z")
    | throw (IO.userError "missing ring element reference")
  let field := (Place.binding f.act "a").below [0]
  let path := via "s" [.index "Ring<u64>" i]
  expectEq (label ++ " descriptors and entry selection")
    (descriptor m.store field, descriptor store field,
      selPlaces cells (ownAt L (0, 4)) m.store f.act path == [field.below [Layout.slots, i]])
    (some (n, 0, n), some (1, 1, 2), true)
  let recorded := rows.any fun
    | .refBind r [q] ⟨none, []⟩ => r == .binding f.act "z" && q == p
    | _ => false
  let occupied := slot == 1
  expectEq (label ++ " captured slot, binding, existence, value and fit")
    (p == field.below [Layout.slots, slot], recorded, store.placeExists p, store.holds p,
      heldFits cells store [] (L.prog.getD 0 {}) "z" (.ref p))
    (true, true, true, occupied, occupied)
  if !occupied then
    expectEq (label ++ " rejected binding supplies no row or frame claim")
      ((run.of "RowEventsAgree").head?, (run.of "FrameAgrees").head?)
      (none, none)
  if legal then
    expectEq label run.findings []
  else
    expectEq label (run.of "realizes") ["function 0 node 4: what it leaves"]

#eval checkIndexAfterSwap "first element after exchange" 2 0 1 true
#eval checkIndexAfterSwap "index at new length selects an empty slot" 2 1 0 false
-- An out-of-bounds index can also wrap back onto the sole occupied slot.
#eval checkIndexAfterSwap "index past new length selects an occupied slot" 3 2 1 false

/-- No reference or index read separates these writes. The exchange must
still count as a change to the descriptor at a. -/
private def directSliceAfterSwap (hi : Nat := 2) (overwrite : Bool := false) : Lowered :=
  let short := full [u 3]
  let long := full [u 1, u 2]
  let prior : List (Ev T) := if overwrite then [.assign (B "b") (.leaf (lit short))] else []
  let base := if hi == 1 || overwrite then B "b" else B "a"
  { prog := [{
      locals := [("a", "Array<u64>", .own), ("b", "Array<u64>", .own), ("z", "Range<u64>", .ref)],
      nodes := [
        nd [.init "a" (.leaf (lit long)), .init "b" (.leaf (lit (if overwrite then long else short)))] [1],
        nd (prior ++ [.swap (B "a") (B "b"), .formRange "z" (B "a") hi hi]) [2],
        nd [.scopeExit [["a", "b", "z"]]] [3],
        nd [retStatus 0] []] }],
    facts := [(0, .le hi hi)], nodeFacts := [((0, 1), .leLen hi base)] }

#guard premisesBesideAcceptance directSliceAfterSwap && factsHoldAt directSliceAfterSwap (fun _ => true)
#guard rangeLenAfter directSliceAfterSwap (0, 1) "z" == some 0

#eval do
  let L := directSliceAfterSwap
  let some (m, f, .ok store _ _) := stepAt L (0, 1)
    | throw (IO.userError "missing literal slice row")
  let val := ownAt L (0, 1)
  expectEq "literal slice's raw descriptor and rejected binding"
    (lenOf cells val m.store f.act (B "a"), lenOf cells val store f.act (B "a"), (checkRun L).findings)
    (some 2, some 1, [("realizes", "function 0 node 1: what it leaves")])

#eval do
  let L := directSliceAfterSwap 1
  expectEq "literal empty slice at the new end"
    (premisesHold L, factsHoldAt L (fun _ => true), rangeLenAfter L (0, 1) "z", (checkRun L).findings)
    (true, true, some 0, [])

#eval do
  let L := directSliceAfterSwap 2 true
  expectEq "exchange after overwriting the donor"
    (premisesBesideAcceptance L, factsHoldAt L (fun _ => true), rejectionsOf L, (checkRun L).of "realizes")
    (true, true, ["REF-4 at node 1"], ["function 0 node 1"])

#eval do
  let ring := indexAfterSwap 3 2
  let observe := fun l => (premisesBesideAcceptance l, factsHoldAt l (fun _ => true),
    rejectionsOf l, (checkRun l).of "realizes")
  expectEq "formation bounds after a storage exchange"
    (observe directSliceAfterSwap, observe ring)
    ((true, true, ["REF-4 at node 1"], ["function 0 node 1: what it leaves"]),
      (true, true, ["OP-4 at node 4"], ["function 0 node 4: what it leaves"]))

/-- Check one row with exactly the given entry facts. -/
private def exchangeRowRules (body : Body T) (entry : AState T) (facts : List (Query T))
    (events : List (Ev T)) (tc : TypeCells T := cells) : List String :=
  let ctx : Ctx T := { tc, pr := fun _ q => facts.contains q, body, node := 0 }
  (passEvents ctx entry events).2.map (·.rule)

private def exchangeRowBody : Body T :=
  { locals := [("a", "Array<u64>", .own), ("b", "Array<u64>", .own),
      ("c", "Array<u64>", .own), ("s", "Array<u64>", .ref), ("x", "u64", .own),
      ("item", "u64", .ref), ("slice", "Range<u64>", .ref)] }

private def exchangeRowEntry : AState T :=
  { live := ["a", "b", "c", "x"], holders := [{ name := "s", targets := [.path (B "a")] }] }

#eval do
  let test := fun facts => exchangeRowRules exchangeRowBody exchangeRowEntry facts
    [.swap (B "a") (B "b"), .formRef "s" (B "c"),
      .formRef "item" (via "s" [.index "Array<u64>" 0])]
  expectEq "subscript through a reference rebound after exchange"
    (test [.ltLen 0 (via "s")], test [.ltLen 0 (B "c")]) (["OP-4"], [])

#eval do
  let index := at_ "a" [.index "Array<u64>" 2]
  let test := fun (indexFirst : Bool) facts => exchangeRowRules exchangeRowBody exchangeRowEntry facts
    [.swap (B "a") (B "b"), if indexFirst then .swap index (B "x") else .swap (B "x") index]
  expectEq "both operands of the next exchange owe their formation bounds"
    (test true [.ltLen 2 (B "a")], test false [.ltLen 2 (B "a")], test false [.ltLen 2 (B "b")])
    (["OP-4"], ["OP-4"], [])

#eval do
  let range : StepR T := .range "Array<u64>" 0 2
  let item := at_ "a" [range, .index "Range<u64>" 0]
  let test := fun (left : Bool) (bound : RPlace T) => exchangeRowRules exchangeRowBody exchangeRowEntry
    [.le 0 2, .leLen 2 bound, .ltLen 0 (at_ "b" [range])]
    [.swap (B "a") (B "b"), if left then .swap item (B "x") else .swap (B "x") item]
  expectEq "a bounded index does not discharge the range of an exchange operand"
    (test true (B "a"), test false (B "a"), test false (B "b")) (["REF-4"], ["REF-4"], [])

#eval do
  let body : Body T := {
    params := [("a", "Array<u64>", .ref), ("b", "Array<u64>", .ref)]
    locals := [("item", "u64", .ref)]
    row := [rowWrites "a", rowWrites "b"] }
  let a : RPlace T := ⟨.refParam "a", []⟩
  let b : RPlace T := ⟨.refParam "b", []⟩
  let test := fun (apart : Bool) => exchangeRowRules body { entryState body with refSubjects := [] }
    (.ltLen 0 b :: (if apart then [.apart a b, .apart b a] else []))
    [.swap (via "a") (via "b"), .formRef "item" (via "a" [.index "Array<u64>" 0])]
  expectEq "exchange across separated reference parameters" (test true, test false) ([], ["REF-2"])

#eval do
  let a := exchangeRowEntry
  let b := { a with holders := [{ name := "s", targets := [.path (B "b")] }] }
  let entry := { a with holders := joinEdges [a.holders, b.holders] }
  let test := fun (intervening : List (Ev T)) =>
    exchangeRowRules exchangeRowBody entry [.le 2 2, .leLen 2 (B "c")]
      ([Ev.swap (via "s") (B "c")] ++ intervening ++ [Ev.formRange "slice" (via "s") 2 2])
  expectEq "the same joined reference receives the donor on each edge"
    (test [], test [.formRef "s" (B "b")]) ([], ["REF-4"])

#eval do
  let body : Body T := { exchangeRowBody with
    locals := exchangeRowBody.locals ++
      [("p", "Paged<u64>", BindMode.own), ("page", "Range<u64>", BindMode.ref)] }
  let entry := { exchangeRowEntry with
    live := "p" :: exchangeRowEntry.live
    holders := [{ name := "page", targets := [.path (at_ "p" [.page "Paged<u64>" 0])] }] }
  let writes := [at_ "p" [.measure Layout.len], at_ "p" [.part "Paged<u64>" .next]]
  let test := fun facts => exchangeRowRules body entry facts
    [.swap (B "a") (B "b"), .call 1 [.ref (B "p")] writes none false,
      .formRange "slice" (via "page") 0 1]
  expectEq "an append preserves a page's captured length"
    (test [.le 0 1, .leLen 1 (via "page")], test [.le 0 1, .leLen 1 (B "p")]) ([], ["REF-4"])

private def resliceFreshPage (exchangePage : Bool := false) (bound : Option String := some "p")
    (hi : Nat := 1) (alias : Bool := false) : Lowered :=
  let paged : T := "Paged<u64>"
  let page := fun name => at_ name [.page paged 0]
  let donor := if exchangePage then "b" else "p"
  let rebind := if alias then [Ev.formRef "r" (via "r")] else []
  { prog := [{
      locals := [("a", paged, .own), ("b", paged, .own), ("p", paged, .own),
        ("r", "Range<u64>", .ref), ("z", "Range<u64>", .ref)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1, u 2]))), .init "b" (.leaf (lit (full [u 3]))),
            .init "p" (.leaf (lit (full [u 4, u 5])))] [1],
        nd ([.swap (B (if exchangePage then "p" else "a")) (B "b"), .formRef "r" (page "p"),
            .assign (at_ "p" [.index paged 0]) (.leaf (lit (u 7)))] ++ rebind ++
            [.formRange "z" (via "r") 0 hi, .scopeExit []]) [2],
        nd [.scopeExit [["a", "b", "p", "r", "z"]]] [3],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 hi)],
    nodeFacts := [((0, 1), .ltPageCount paged 0 (B donor)), ((0, 1), .ltLen 0 (B "p"))] ++
      (bound.toList.map fun name => ((0, 1), .leLen hi (page name))) }

private def checkFreshPage (label : String) (L : Lowered) (len : Nat) : IO Unit := do
  let run := checkRun L
  expectEq label
    (premisesBesideAcceptance L, factsHoldAt L (fun _ => true), rejectionsOf L, run.findings, run.exit,
      rangeLenAfter L (0, 1) "r", rangeLenAfter L (0, 1) "z")
    (true, true, [], [], some 0, some len, some 1)

#eval checkFreshPage "a page captured inside the row survives an element write" resliceFreshPage 2
#eval checkFreshPage "a fresh page captures the exchanged value's length"
  (resliceFreshPage true (some "b")) 1
#eval checkFreshPage "a rebinding to the same page keeps its original captured length"
  (resliceFreshPage true (some "b") (alias := true)) 1

#eval do
  let missing := resliceFreshPage false none
  let stale := resliceFreshPage true (some "p") 2
  expectEq "a fresh page requires a bound true at capture"
    (factsHoldAt missing (fun _ => true), rejectionsOf missing,
      factsHoldAt stale (fun _ => true), rangeLenAfter stale (0, 1) "r", rejectionsOf stale)
    (true, ["REF-4 at node 1"], true, some 1, ["REF-4 at node 1"])

/-- The loop first uses page zero and then uses its one-element prefix. Both
arrive at the same row, where an element write preserves their captured lengths. -/
private def reslicePageCover (index : Bool := false) : Lowered :=
  let page := at_ "p" [.page "Paged<u64>" 0]
  let form : Ev T := if index then .formRef "z" (via "r" [.index "Range<u64>" 1])
    else .formRange "z" (via "r") 0 1
  { prog := [{
      locals := [("a", "u64", .own), ("b", "u64", .own), ("p", "Paged<u64>", .own),
        ("more", "bool", .own), ("again", "bool", .own), ("r", "Range<u64>", .ref),
        ("z", if index then "u64" else "Range<u64>", .ref)],
      nodes := [
        nd [.init "a" (.leaf (lit (u 1))), .init "b" (.leaf (lit (u 2))),
            .init "p" (.leaf (lit (full [u 3, u 4]))), .init "more" (.leaf (lit (bool true))),
            .init "again" (.leaf (lit (bool true)))] [1],
        nd [.formRef "r" page] [2],
        nd [.branch (B "more")] [3, 6],
        nd [.swap (B "a") (B "b"), .assign (at_ "p" [.index "Paged<u64>" 0]) (.leaf (lit (u 7))),
            form, .scopeExit []] [4],
        nd [.formRef "r" (page.extend [.range "Range<u64>" 0 1])] [5],
        nd [.assign (B "more") (.leaf (bare (B "again"))), .assign (B "again") (.leaf (lit (bool false))),
            .scopeExit []] [] (some 2),
        nd [.scopeExit [["a", "b", "p", "more", "again", "r", "z"]]] [7],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 1)],
    nodeFacts := [((0, 3), .ltLen 0 (B "p")), ((0, 3), .leLen 1 (via "r")),
      ((0, 4), .leLen 1 page)] }

#eval do
  let L := reslicePageCover
  let some (_, state, _) := nodeAt? cells L.prog L.pr 0 3
    | throw (IO.userError "missing re-slice row")
  let anchor := at_ "p" [.page "Paged<u64>" (.header 2 "r" (.binding "p") [.page] 0)]
  let some holder := state.holders.find? (fun (h : Holder T) => h.name == "r")
    | throw (IO.userError "missing range on entry to the re-slice row")
  expectEq "the loop joins both range captures at the page prefix"
    (holder.targets == [Loc.cover anchor (2, "r") [] false] && holder.invalid.isNone) true
  let visits := (machinesFrom L 40 (Machine.start L) []).filterMap fun (m, vals) => do
    let (strand, frame) ← rootFrame m
    guard (frame.point == (0, 3) && strand.pending.isEmpty)
    let .ok out _ _ := execRow strand.reach (L.rowAt (0, 3) frame.act) m.store [] | none
    let val := valOf vals frame.act
    let len := fun store name => lenOf cells val store frame.act (via name)
    let slot := (Place.binding frame.act "p").below [Layout.slots, 0]
    let written : Option Held := some (Held.owned (u 7))
    return (len m.store "r", len out "r", len out "z", out.get? slot == written)
  expectEq "both captures retain their length through the initialized element write"
    visits [(some 2, some 2, some 1, true), (some 1, some 1, some 1, true)]
  let run := checkRun L
  expectEq "the re-slice of either capture is accepted and realizes the row"
    (premisesBesideAcceptance L, factsHoldAt L (fun _ => true), rejectionsOf L, run.findings, run.exit)
    (true, true, [], [], some 0)

#eval expectEq "range capture does not prove an index below its length"
  (rejectionsOf (reslicePageCover true)) ["OP-4 at node 3"]

#eval do
  let paged : T := "Paged<Array<u64>>"
  let tc : TypeCells T := { cells with
    elem := fun t => if t == paged then some "Array<u64>" else cells.elem t
    window := fun t => t == paged || cells.window t
    pageSize := fun t => if t == paged then 4 else cells.pageSize t
    rangeKind := fun t => if t == paged then some .run else cells.rangeKind t }
  let body : Body T := { exchangeRowBody with locals := ("p", paged, .own) :: exchangeRowBody.locals }
  let entry := { exchangeRowEntry with
    live := "p" :: exchangeRowEntry.live
    holders := [{ name := "s", targets := [.cover (at_ "p" [.page paged 0]) (0, "s") [] false] }] }
  let test := fun base => exchangeRowRules body entry [.le 2 2, .leLen 2 base]
    [.swap (via "s") (B "b"), .formRange "slice" (via "s") 2 2] tc
  expectEq "a window below a page cover uses the exchanged length"
    (test (via "s"), test (B "b")) (["REF-4"], [])

/-- Page zero is selected through a reference rebound earlier in the row.
The entry binding names a one-element window. -/
def pageAfterRebind (target : String) : Lowered :=
  { prog := [{
      locals := [("a", "Paged<u64>", .own), ("b", "Paged<u64>", .own),
        ("r", "Paged<u64>", .ref), ("s", "Range<u64>", .ref)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1])))] [1],
        nd [.init "b" (.leaf (lit (full [u 1, u 2])))] [2],
        nd [.formRef "r" (B "a")] [3],
        nd [.formRef "r" (B target), .formRef "s" (via "r" [.page "Paged<u64>" 0])] [4],
        nd [.scopeExit [["a", "b", "r", "s"]]] [5],
        nd [retStatus 0] []] }] }

def pageBaseLen (l : Lowered) : Option Nat := do
  let (m, f, _) ← stepAt l (0, 3)
  let (c, a, node) ← nodeAt? cells l.prog l.pr 0 3
  let (_, n) ← Kernel.pageBaseLen c Sym.own f.act (stepStoreBefore l m) a node.evs (via "r")
  return n

#guard premisesHold (pageAfterRebind "a") && premisesHold (pageAfterRebind "b")
#eval expectEq "page through the old binding" (checkRun (pageAfterRebind "a")).findings []
#eval expectEq "page through the new binding" (checkRun (pageAfterRebind "b")).findings []
#guard rangeLenAfter (pageAfterRebind "a") (0, 3) "s" == some 1
#guard rangeLenAfter (pageAfterRebind "b") (0, 3) "s" == some 2
#eval expectEq "page base with no change" (pageBaseLen (pageAfterRebind "a")) (some 1)
#eval expectEq "page base after rebinding" (pageBaseLen (pageAfterRebind "b")) (some 2)

/-- Bind r to a and then b in the page's own node. The changed lowering
writes b both times, leaving the last binding and the page unchanged. -/
def pageAfterTwoBindings (wrongFirst : Bool) : Lowered :=
  let l := pageAfterRebind "b"
  let b := l.prog.getD 0 {}
  let node := b.nodes.getD 3 {}
  let twice := { node with evs := .formRef "r" (B "a") :: node.evs }
  let change := patchRow (fun p h => match p.root with
    | .binding act "r" => .ref (Place.binding act "b")
    | _ => h) id
  { l with prog := [{ b with nodes := b.nodes.set 3 twice }],
           patch := if wrongFirst then [((0, 3), change)] else [] }

def pageBindingChecks (wrongFirst : Bool) : Option (Bool × Bool × Option Nat × Option String) := do
  let l := pageAfterTwoBindings wrongFirst
  guard (premisesHold l && rangeLenAfter l (0, 3) "s" == some 2)
  let (m, f, .ok store rows _) ← stepAt l (0, 3) | none
  let (c, a, node) ← nodeAt? cells l.prog l.pr 0 3
  let captures := nodeCaptures c Sym.own f.act (stepStoreBefore l m) a node.evs
  return (refBindsMatch c Sym.own m.store store f.act a node.evs rows captures,
    boundRefsHeld cells Sym.own m.store f.act store captures, pageBaseLen l, firstUnrealized l)

#eval expectEq "page after a then b" (pageBindingChecks false) (some (true, true, some 2, none))
#eval expectEq "page with first binding changed to b" (pageBindingChecks true)
  (some (false, true, some 2, some "function 0 node 3: what it leaves"))

/-- The loop gives cur a cover, anchored at the head's range `a[ι0..ι1]`:
the backedge's `cur = &cur^[0..1]` adds a second static shape under `a`. Its
length on entry to node 4 is two. Shorten it to one, take a slice, then
optionally replace that slice. The first round of the summaries asks REF-4's
bound of the re-slice of the head's path, which the facts state over the
identities. The slice is of what `cur` holds after the shortening, `cur^[0..1]`
on entry, so only a bound of at most one is stated of it [REF-4: `hi <= len`
in the state before the step]. The fixture's facts are checked at node 4 only. -/
def sliceAfterShortening (lo hi : Nat) (again : Bool) : Lowered :=
  let last : List (Ev T) := if again then [.formRange "view" (via "cur") 0 1] else []
  let shortened : RPlace T := via "cur" [.range "Range<u64>" 0 1]
  { prog := [{
      locals := [("a", "Array<u64>", .own), ("more", "bool", .own),
        ("cur", "Range<u64>", .ref), ("view", "Range<u64>", .ref)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRange "cur" (B "a") 0 2] [3],
        nd [.branch (B "more")] [4, 7],
        nd ([.formRange "cur" (via "cur") 0 1, .formRange "view" (via "cur") lo hi] ++ last) [5],
        nd [.formRange "cur" (via "cur") 0 1] [6],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["a", "more", "cur", "view"]]] [8],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 1), (0, .le 0 2), (0, .leLen 2 (B "a")),
      (0, .leLen 1 (at_ "a" [headRange 3 "cur" (.binding "a") "Array<u64>"])),
      (0, .le lo hi), (0, .leLen 1 (via "cur")), (0, .leLen hi (via "cur")),
      (0, .leLen 1 shortened)] ++ (if hi ≤ 1 then [(0, .leLen hi shortened)] else []) }

/-- Check the actual length independently of whether the formation is
valid. Even an empty slice needs both endpoints within the input. -/
def shorteningChecks (l : Lowered) (len : Nat) : Option (Bool × Bool × Option String) := do
  guard (premisesBesideAcceptance l && coveredAt l 0 4 "cur" && factsHoldAt l (· == 4))
  guard (rangeLenAfter l (0, 4) "view" == some len)
  let (m, f, .ok store _ _) ← stepAt l (0, 4) | none
  let (c, a, node) ← nodeAt? cells l.prog l.pr 0 4
  let val := ownAt l (0, 4)
  let captures := nodeCaptures c val f.act (stepStoreBefore l m) a node.evs
  return (accepted cells l.pr l.prog, boundRefsHeld cells val m.store f.act store captures, firstUnrealized l)

-- The judgment accepts exactly the slices the machine can form, since the
-- bound it asks is of what `cur` holds after the shortening.
#eval expectEq "shortened range, common prefix" (shorteningChecks (sliceAfterShortening 0 1 false) 1)
  (some (true, true, none))
#eval expectEq "shortened range, longer prefix" (shorteningChecks (sliceAfterShortening 0 2 false) 1)
  (some (false, false, some "function 0 node 4: what it leaves"))
#eval expectEq "legal prefix rebound" (shorteningChecks (sliceAfterShortening 0 1 true) 1)
  (some (true, true, none))
#eval expectEq "longer prefix rebound" (shorteningChecks (sliceAfterShortening 0 2 true) 1)
  (some (false, false, some "function 0 node 4: what it leaves"))
#eval expectEq "empty slice at end" (shorteningChecks (sliceAfterShortening 1 1 false) 0)
  (some (true, true, none))
#eval expectEq "empty slice beyond end" (shorteningChecks (sliceAfterShortening 2 2 false) 0)
  (some (false, false, some "function 0 node 4: what it leaves"))

/-- Change only the first range write. The next formation reads the
reference the machine actually wrote. -/
def changeFirstRange (change : Place → List Place → Place × List Place) : Row Pt → Row Pt
  | .read p k => .read p fun h => changeFirstRange change (k h)
  | .write p (.range b es _) next =>
    let (b', es') := change b es
    .write p (.range b'.run es') next
  | row => row

/-- Re-slice a covered reference twice and then restore it from its
owner. The final binding cannot distinguish the first two writes. The
second slice is of what the first left in `cur`, `cur^[0..2]` on entry, whose
bound the facts state, as they state the bound of the backedge's re-slice of
the path `a[0..2]`. -/
def coveredWrites (change : Place → List Place → Place × List Place) (valid : Bool) : IO Unit := do
  let l := sliceAfterShortening 0 2 false
  let b := l.prog.getD 0 {}
  let slice : Ev T := .formRange "cur" (via "cur") 0 2
  let node := nd [slice, slice, .formRange "cur" (B "a") 0 2] [5]
  let l := { l with
    prog := [{ b with nodes := b.nodes.set 4 node }]
    patch := [((0, 4), changeFirstRange change)]
    facts := l.facts ++ [(0, .leLen 1 (at_ "a" [.range "Array<u64>" 0 2])),
      (0, .leLen 2 (via "cur" [.range "Range<u64>" 0 2]))] }
  expectEq "covered bindings and node facts"
    (premisesHold l && coveredAt l 0 4 "cur" && factsHoldAt l (· == 4)) true
  let some (m, f, .ok store rows _) := stepAt l (0, 4) | throw (IO.userError "no formation step")
  let some (c, a, _) := nodeAt? cells l.prog l.pr 0 4 | throw (IO.userError "no formation node")
  let root := Root.binding f.act "cur"
  let some (.range base [p, q] _) := m.store.root? root | throw (IO.userError "expected two elements")
  let writes := rows.filterMap fun
    | .refBind r es ⟨some b, []⟩ => if r == root then some (b.toPlace, es) else none
    | _ => none
  let first := change base [p, q]
  expectEq "second slice reads the first write, third restores the input"
    (writes == [first, first, (base, [p, q])]) true
  let val := ownAt l (0, 4)
  let captures := nodeCaptures c val f.act (stepStoreBefore l m) a node.evs
  expectEq "same final binding" (boundRefsHeld cells val m.store f.act store captures) true
  expectEq "covered writes and first unrealized step"
    (refBindsMatch c val m.store store f.act a node.evs rows captures, firstUnrealized l)
    (if valid then (true, none) else (false, some "function 0 node 4: what it leaves"))

#eval coveredWrites (fun b es => (b, es)) true
#eval coveredWrites (fun b es => (b, es.take 1)) false
#eval coveredWrites (fun b es => (b, es.reverse)) false
#eval coveredWrites (fun b es => (b.below [Layout.slots], es)) false

inductive SliceCall where
  | ordinary | update | tail

/-- The loop gives cur a cover under the incoming range p, anchored at the
head's range `p[ι0..ι1]`: the backedge's `cur = &cur^[0..1]` adds a second
static shape, whose first-round bound the facts state over the identities. At
node 4, shorten cur to one element and pass a slice directly as an argument
[REF-4]. The slice is of what cur holds after the shortening, so the facts
state at most one of it. The self-tail call transfers once, passing false for
more. -/
def sliceArgument (kind : SliceCall) (hi : Nat) : Lowered :=
  let arg : Arg T := .ref (via "cur" [.range "Range<u64>" 0 hi])
  let shortened : RPlace T := via "cur" [.range "Range<u64>" 0 1]
  let leave := [["x", "cur"], ["more", "p"]]
  let call : List (Ev T) := match kind with
    | .ordinary => [.call 2 [.own (lit (u 0)), arg] [] (some "x") false]
    | .update => [.update (B "x") 2 [arg] []]
    | .tail => [.call 1 [.own (lit (bool false)), arg] [] none true, .scopeExit leave]
  let next : Node T := match kind with
    | .tail => nd [.transfer 1 2] []
    | _ => nd [.scopeExit leave] [7]
  let callee : OwnProgram T := match kind with
    | .tail => []
    | _ => [{ params := [("x", "u64", .own), ("p", "Range<u64>", .ref)], result := some "u64",
              nodes := [nd [.ret (some (.leaf (bare (B "x")))) none] []] }]
  { prog := [{
      locals := [("a", "Array<u64>", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (at_ "a" [.range "Array<u64>" 0 2])] [] none false] [2],
        nd [.scopeExit [["a"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "Range<u64>", .ref)],
      locals := [("x", "u64", .own), ("cur", "Range<u64>", .ref)], row := [rowReads "p"],
      nodes := [
        nd [.branch (B "more")] [1, 6],
        nd [.init "x" (.leaf (lit (u 0))), .formRange "cur" (via "p") 0 2] [2],
        nd [.branch (B "more")] [4, 3],
        nd [.formRange "cur" (via "cur") 0 1, .scopeExit []] [] (some 2),
        nd (.formRange "cur" (via "cur") 0 1 :: call) [5],
        next,
        nd [.scopeExit [["more", "p"]]] [7],
        nd [retUnit] []] }] ++ callee,
    facts := [(0, .le 0 2), (0, .leLen 2 (B "a")), (1, .le 0 1), (1, .le 0 2),
      (1, .leLen 1 ⟨.refParam "p", [headRange 2 "cur" (.refParam "p") "Range<u64>"]⟩),
      (1, .leLen 2 ⟨.refParam "p", []⟩), (1, .leLen 1 (via "cur")), (1, .leLen hi (via "cur")),
      (1, .leLen 1 shortened)] ++ (if hi ≤ 1 then [(1, .leLen hi shortened)] else []) }

/-- The named binding and static locations must still match. Inspect the
actual argument or temporary and the argument check at the call node. -/
def sliceArgumentChecks (kind : SliceCall) (hi : Nat) : IO Unit := do
  let l := sliceArgument kind hi
  expectEq "argument program premises" (premisesBesideAcceptance l) true
  expectEq "the slice's bound is proved of what cur holds after shortening"
    (accepted cells l.pr l.prog) (decide (hi ≤ 1))
  expectEq "cover and facts at node 4" (coveredAt l 1 4 "cur", factsHoldAt l (· == 4)) (true, true)
  let some (m, f, .ok store rows ctl) := stepAt l (1, 4) | throw (IO.userError "no call step")
  let some (c, a, node) := nodeAt? cells l.prog l.pr 1 4 | throw (IO.userError "no call node")
  let val := ownAt l (1, 4)
  let before := stepStoreBefore l m
  let captures := nodeCaptures c val f.act before a node.evs
  expectEq "named binding and static locations" (boundRefsHeld cells val m.store f.act store captures,
    refBindsMatch c val m.store store f.act a node.evs rows captures) (true, true)
  if let .tail := kind then
    let selected := eventSelectionsMatch c val f.act before (RowEvent.accesses rows) a 0 0 node.evs
    expectEq "reference selection at tail preparation" selected (decide (hi ≤ 1))
  let arg := match ctl with
    | .call _ args _ _ => args.lookup "p"
    | .scopeExit .. => store.root? (.binding f.act (tempName "arg" 1))
    | _ => none
  let some (.range _ [_] _) := arg | throw (IO.userError "expected one element in the argument")
  let ok := callArgsMatch c l.prog val store f.act a node.evs rows ctl &&
    tailArgsHeld c val store f.act a node.evs
  let run := checkRun l
  expectEq "lowered call returns" run.exit (some 0)
  expectEq "argument and first unrealized step" (ok, (run.of "realizes").head?)
    (if hi ≤ 1 then (true, none) else (false, some "function 1 node 4: what it leaves"))

#eval sliceArgumentChecks .ordinary 1
#eval sliceArgumentChecks .ordinary 2
#eval sliceArgumentChecks .update 1
#eval sliceArgumentChecks .update 2
#eval sliceArgumentChecks .tail 1
#eval sliceArgumentChecks .tail 2

/-! ## The subscript cell a reference formation uses

At a head of 1 the first element is in slot 1. Only the tag of the
subscript changes. The formation names a u64 in either case. -/

def ringFormation (tag : T) : Lowered :=
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "w" (.leaf (lit ringHeadOne))] [1],
        nd [.formRef "r" (at_ "w" [.index tag 0])] [2],
        nd [.scopeExit [["w", "r"]]] [3],
        nd [retStatus 0] []] }] }

#guard premisesHold (ringFormation "Ring<u64>")
#guard realizedThroughout (checkRun (ringFormation "Ring<u64>"))
#guard ((checkRun (ringFormation "Ring<u64>")).of "FrameAgrees").isEmpty
#guard missesOnly (ringFormation "Slots<u64>") ["callsTyped"]
#eval expectEq "ringFormation's wrong storage at the subscript"
  ((checkRun (ringFormation "Slots<u64>")).of "realizes") ["function 0 node 1: what it forms"]
#guard ((checkRun (ringFormation "Slots<u64>")).of "RowEventsAgree").head? == some "function 0 node 1"
#guard ((checkRun (ringFormation "Slots<u64>")).of "FrameAgrees").head? == some "function 0 node 2"

/-! ## Places used to compute a return or a shared value

The only use of symbol 100 is in the source of the final operation at
node 2. The binding gives it value 0. At head 1 the first element is in
slot 1, while reading the same index as a Slots subscript finds a hole. -/

def operandEvent (sharing : Bool) (s : Src T) : Ev T :=
  if sharing then .share "x" s "u64" else .ret (some s) none

def operandRead (sharing : Bool) (p : RPlace T) : Lowered :=
  let e := operandEvent sharing (.leaf (bare p))
  let rest := if sharing then
      [nd [e] [3], nd [.scopeExit [["x", "i", "w"]]] [4], nd [retStatus 0] []]
    else [nd [e] []]
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("i", "u64", .own), ("x", "Shared", .own)],
      syms := [(100, "i")], result := some (if sharing then "Status" else "u64"),
      nodes := [nd [.init "w" (.leaf (lit ringHeadOne))] [1],
        nd [.init "i" (.leaf (lit (u 0)))] [2]] ++ rest }],
    facts := [(0, .ltLen 100 (B "w"))] }

/-- Check the row independently of the list of places used by the statements. -/
def operandResult (sharing : Bool) : Bool :=
  let good := operandRead sharing (ringAt 100)
  let bad := operandRead sharing (slotsSub 100)
  premisesHold good && holeAtFrame bad (slotsSub 100) &&
    (match stepAt bad (0, 2) with | some (_, _, .stuck _) => true | _ => false) &&
    match stepAt good (0, 2) with
    | some (_, _, .ok _ _ (.ret [v])) => !sharing && natOf (.owned v) == 1
    | some (_, _, .ok _ _ (.create .shared _ v _ _)) => sharing && natOf (.owned v) == 1
    | _ => false

#guard operandResult false
#guard operandResult true

def operandIndex (sharing : Bool) : Option Nat :=
  let L := operandRead sharing (ringAt 100)
  (stepAt L (0, 2)).map fun (m, f, _) => valOf (stepVals L m []) f.act 100

#eval expectEq "return index" (operandIndex false) (some 0)
#eval expectEq "share index" (operandIndex true) (some 0)
#guard (operandEvent false (.leaf (bare (ringAt 100)))).places == [ringAt 100]
#guard (operandEvent true (.leaf (bare (ringAt 100)))).places == [ringAt 100]

def mixedOperand : Src T := .agg false 0 [bare (ringAt 100), lit (u 0), mv (B "q")]

#guard (Ev.ret (some mixedOperand) (some (via "r"))).places == [ringAt 100, B "q", via "r"]
#guard (operandEvent true mixedOperand).places == [ringAt 100, B "q"]

def operandTyped (sharing : Bool) (p : RPlace T) : Bool :=
  (operandEvent sharing (.leaf (bare p))).places.all (typedIn (operandRead sharing p))

#guard operandTyped false (ringAt 100) && !operandTyped false (slotsSub 100)
#guard operandTyped true (ringAt 100) && !operandTyped true (slotsSub 100)
#guard missesOnly (operandRead false (slotsSub 100)) ["callsTyped"]
#guard missesOnly (operandRead true (slotsSub 100)) ["callsTyped"]

/-! ## Inputs to the edge release proof -/

/-- The projected move sees the complete owner, and reinitialization is
in the node after the release of its sibling and shell. -/
def afterCleanup : Lowered :=
  { prog := [{
      locals := [("o", "Outer", .own), ("i", "Inner", .own)],
      nodes := [
        nd [.init "o" (.leaf (lit (strct [strct [u 1], u 2]))),
          .init "i" (.leaf (mv (at_ "o" [.field 0]))), .scopeExit []] [1],
        nd [.assign (B "o") (.leaf (lit (strct [strct [u 3], u 4])))] [2],
        nd [.scopeExit [["o", "i"]]] [3],
        nd [retStatus 0] []] }] }

#guard premisesHold afterCleanup && realizedThroughout (checkRun afterCleanup)
#guard releasedAt afterCleanup (0, 0) == releasedAt missingSibling (0, 0)
#guard !releasesEmptyPlace afterCleanup (0, 0)

#guard !releaseInputsFormed repeatedExit.prog
#guard !releaseInputsFormed repeatedCover.prog
#guard (repeatedCover.prog[0]?.bind (·.nodes[1]?)).any fun n => !releaseEventsFormed n.evs
#guard !releaseInputsFormed reusedShell.prog
#guard releaseInputsFormed missingSibling.prog
#guard releaseInputsFormed afterCleanup.prog
#guard releaseInputsFormed twoCovers.prog && releaseInputsFormed twoDisplacements.prog
#guard releaseInputsFormed selfTransfer.low.prog
#eval expectNone "accepted cases missing release inputs" (labeled.filterMap fun (name, c) =>
  if c.kind == "accept" && !releaseInputsFormed c.low.prog then some name else none)

/-- Check the moves of a successful exit row. A stuck row gives no
verdict, so it cannot satisfy a guard expecting a rejected move. -/
def movesAtEntry (L : Lowered) : Option Bool :=
  let m := Machine.start L
  match rootFrame m, L.prog[0]? with
  | some (st, f), some b =>
    let row := L.rowAt f.point f.act
    match b.nodes[0]?, execRow st.reach row m.store [] with
    | some node, .ok _ es (.scopeExit ..) =>
      some (edgeMovesFit cells b f.act st.reach row f.point m.store node.evs (RowEvent.accesses es))
    | _, _ => none
  | _, _ => none

#guard movesAtEntry missingSibling == some false
#guard movesAtEntry afterCleanup == some true

/-- Both roots start with the same complete value. After moving o.0,
vary only the root reached by the next write or consumption. Test the
ordered accesses independently of the graph's structural checks. -/
def afterFieldMove (next : Ev T) : Option Bool :=
  let src : Src T := .leaf (lit (strct [strct [u 1], u 2]))
  movesAtEntry { prog := [{
    locals := [("o", "Outer", .own), ("other", "Outer", .own),
      ("i", "Inner", .own), ("saved", "Outer", .own)]
    nodes := [
      nd [.init "o" src, .init "other" src, .init "i" (.leaf (mv (at_ "o" [.field 0]))),
        next, .scopeExit []] [1],
      nd [retStatus 0] []] }] }

#guard afterFieldMove (.assign (at_ "o" [.field 1]) (.leaf (lit (u 3)))) == some false
#guard afterFieldMove (.assign (at_ "other" [.field 1]) (.leaf (lit (u 3)))) == some true
#guard afterFieldMove (.init "saved" (.leaf (mv (B "o")))) == some false
#guard afterFieldMove (.init "saved" (.leaf (mv (B "other")))) == some true

-- A cover may include the root itself. An end take always consumes a
-- slot under it, so the binding still holds the shortened window.
def popFrom (path : Path) : Bool :=
  let m := Machine.start afterCleanup
  match rootFrame m with
  | some (st, f) =>
    edgeMovesFit cells { locals := [("s", "Slots<u64>", .own)] } f.act st.reach
      (.finish (.goto f.point)) f.point m.store [.pop (B "s") "x"]
      [{ kind := .consume, place := (Place.binding f.act "s").below path }]
  | none => false

#guard popFrom [Layout.slots, 0]
#guard !popFrom []

/-- Both variants have two fields. Only the active one's path is legal.
A later overwrite under the same root can destroy the remaining sibling. -/
def payloadMove (tag i : Nat) (later : List Access) : Bool :=
  let q := Place.binding oneAct "e"
  let s := (Machine.start afterCleanup).store.setRoot q.root (some (.owned (strct [u 1, u 2])))
  projectedMoveFits cells { locals := [("e", "E", .own)] } oneAct s
    (at_ "e" [.payload tag 0]) (q.below [i]) later

#guard payloadMove 0 0 []
#guard !payloadMove 1 0 []
#guard !payloadMove 0 1 []
#guard !payloadMove 0 0 [{ kind := .write, place := (Place.binding oneAct "e").below [1] }]
#guard !payloadMove 0 0 [{ kind := .consume, place := Place.binding oneAct "e" }]
#guard payloadMove 0 0 [{ kind := .write, place := Place.binding oneAct "other" }]

/-! ## Applications of the shared proof interfaces -/

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

-- Ordinary edits need root type equality, and reads discharge that
-- premise by their kind, including reads on the way to an atomic state.
-- Neither requires a separate fact about the edited address.
example {d : RowContext C P Ty} {pre : List (Ev Ty)} {e : Ev Ty} {s : Store}
    {prior : List RowEvent} {G : TargetMap} {x : RowAccess d.toRowRun}
    {sa : SAccess Ty} {h : Holder Ty} {w : RowSelection Ty}
    (boundary : d.boundary pre s prior) (prefixFacts : d.prefixFacts pre s prior)
    (event : x.atEvent pre e sa) (facts : x.factsAt sa)
    (pop : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none)
    (cmp : CompareAt d.context (d.R.val d.m d.f) d.m.store x.before d.f.act)
    (sel : ∃ (l : Loc Ty) (y : Sel), l ∈ sa.locs ∧
      l.selectsUnder d.R.tc (d.R.val d.m d.f) x.before d.f.act G y ∧ x.access.place ∈ y.places)
    (roots : x.access.kind ≠ .read → d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before)
    (begin : ∀ n p guard, e = .atomicBegin n p guard → x.access.kind = .read)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders)
    (survives : h ∈ (evStep d.context (d.captures pre).input e).1.holders)
    (valid : h.invalid = none) (unbound : h.name ∉ e.boundRefs)
    (witness : w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.before (d.R.rootTy d.st.frames x.before) d.b h) :
    x.KeepsPath h w :=
  (RowEditAccess.rowEditShares C P Ty d pre e s prior G x sa h w boundary prefixFacts event facts pop cmp sel
    roots begin shared member survives valid unbound witness).1

-- A prefix stops at the same access count for an update target as for
-- an ordinary take, and preserves the mark that records the old value.
example (point : P) (n : Nat) (p : Place) (k : Held → Row P) (mark : Bool) :
    Row.beforeAccess point (n + 1) (.consume p k mark) =
      .consume p (fun v => Row.beforeAccess point n (k v)) mark := by rfl

example {tc : TypeCells Ty} {b : Body Ty} {v : Valuation} {s : Store} {act : ActId}
    {p : RPlace Ty} {sel : Sel} (h : resolvePlace tc b v s act p = some sel) :
    concretize tc v s act p = some sel := concretize_of_resolvePlace h

example {tc : TypeCells Ty} {val : Valuation} {store : Store} {act : ActId}
    {ls : List (Loc Ty × Ty)} {rs : List (Place × (Owned → List ObjId))} {k : Nat} {q : Place}
    {w : Owned → List ObjId} (h : releasesMatch tc val store act ls rs = true)
    (hk : rs[k]? = some (q, w)) :
    ∃ l t, ls[k]? = some (l, t) ∧ concretizesB tc val store act l q = true ∧
      ∀ v, store.get? q = some (.owned v) → w v = releaseWalk tc t v :=
  releasesMatch_at h hk

example {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
    {fn j : Nat} (hr : R.runs m st f fn j) {store : Store} {evs : List RowEvent} {ends : List String}
    {rel : List (Place × (Owned → List ObjId))} {n : P}
    (hres : R.result m st f = .ok store evs (.scopeExit ends rel n)) {b : Body Ty} {node : Node Ty}
    {a : AState Ty} (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a) :
    ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
      ∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧
        ∀ v, store.get? q = some (.owned v) → w v = releaseWalk R.tc t v :=
  releaseWalkOrder_edges hr hres hb hn ha

example : DistinctReleases → OccupiedReleases → ReleaseFixedPerEdge :=
  releaseFixedPerEdge_of_parts

-- Occupancy holds in the store left by the row, independently of distinctness.
example (frames : FramesAgree) {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P}
    {fn j : Nat} (hr : R.runs m st f fn j) (inputs : EdgeInputs R)
    {store : Store} {evs : List RowEvent} {ends : List String}
    {rel : List (Place × (Owned → List ObjId))} {n : P}
    (hres : R.result m st f = .ok store evs (.scopeExit ends rel n)) :
    ∀ pw ∈ rel, store.holds pw.1 = true :=
  occupiedReleases_of_framesAgree frames C P Ty R m st f fn j hr inputs store evs ends rel n hres

example : FramesAgree → FirstEventReady → NoHoleObserved :=
  noHoleObserved_of_framesAgree

-- The same first-event statement applies to a return or share, with
-- either a single or an aggregate source, even if execution gets stuck.
example {R : Realized C P Ty} {m : Machine P} {st : Strand P}
    {f : Frame P} {fn j : Nat} (hr : R.runs m st f fn j) {b : Body Ty} {node : Node Ty}
    {a : AState Ty} (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (src : Src Ty) (x : String) (t : Ty) (p : RPlace Ty) (hp : p ∈ src.places)
    (he : node.evs.head? = some (.ret (some src) none) ∨ node.evs.head? = some (.share x src t)) :
    placeReady (ctxAt R.tc (R.pr fn) b j) a p := by
  have h : FirstEventReady := firstEventReady
  rcases he with he | he
  · exact h C P Ty R m st f fn j hr b node a hb hn ha (.ret (some src) none) (by simp [he]) p
      (by simpa [Ev.places] using hp)
  · exact h C P Ty R m st f fn j hr b node a hb hn ha (.share x src t) (by simp [he]) p hp

-- A substituted write of an update is covered even when the row gets stuck.
example (hf : FramesAgree) {R : Realized C P Ty} {m : Machine P} {st : Strand P}
    {f : Frame P} {fn j : Nat} (hr : R.runs m st f fn j) {b : Body Ty} {node : Node Ty}
    {a : AState Ty} (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    {target p : RPlace Ty} {callee : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    (he : node.evs.head? = some (.update target callee args ws)) (hp : p ∈ ws)
    {sel : Sel} (hs : resolvePlace R.tc b (R.val m f) m.store f.act p = some sel) :
    ∀ q ∈ sel.places, ∃ l ∈ resolve a p, concretizesB R.tc (R.val m f) m.store f.act l q = true := by
  have h : ResolveAgreesWithConcretize := resolveAgreesWithConcretize_of_framesAgree hf
  exact h C P Ty R m st f fn j hr b node a hb hn ha (.update target callee args ws)
    (by simp [he]) p (by simp [Ev.places, hp]) sel hs

end

/-! ### What a valid holder selects at the row's end (#1137)

`finalFit` tests the decidable premises of `RowHeldFit` at one step. The
frame agrees on entry and the row leaves no pending destination. The holder
is valid at the node's exit with one location, and its final selection of
the single place `q` meets `RowSelected`'s three conjuncts, as the output
shapes meet `fitsIn`. It gives whether the location is a cover, whether `q`
holds a value and whether that value fits. -/
def finalFit (L : Lowered) (pr : Nat → Nat → Query T → Bool) (fn j : Nat) (x : String) (q : Place) :
    Option (Bool × Bool × Bool) := do
  let (m, f, .ok s es ctl) ← stepAt L (fn, j) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog pr fn j
  let b := c.body
  let some out ← (analyzeBody cells (pr fn) b).pass.outs[j]? | none
  let h ← out.holders.find? (·.name == x)
  let [loc] := h.targets | none
  let ty := frameTypes L st.frames s
  let w : RowSelection T := ⟨.ref q, [q], loc⟩
  guard (!node.transfers && ctl.pendingDest.isEmpty && h.invalid.isNone &&
    frameAgrees cells Sym.own m.store m.trace (frameTypes L st.frames m.store) b f.act [] [] a &&
    fitsIn cells s b f.act [] out &&
    selectedIn cells Sym.own s (m.afterRow st.id s es).trace ty b f.act (rowHoles m.store b f.act []) h w &&
    w.held.qualified cells s ty b h && w.loc.knownTyped cells Sym.own s ty f.act)
  let covered := match loc with
    | .cover .. => true
    | .path _ => false
  return (covered, s.holds q, heldFits cells s [] b x w.held)

/-! #### A subscript below a cover after an end take

The two fields both start full. The loop leaves the cursor at field 1,
whose location is a cover of the pair. Node 5 takes the last element.
Node 6 forms a reference to offset i, in a local or in a reached parameter.
Both offsets are below capacity and only offset zero is below length. -/

def slotAfterTake (passed : Bool) (i : Nat) : Lowered :=
  let e := strct [u 1, u 2]
  let w := full [e, e]
  let init : Ev T := .init "t" (.leaf (lit (strct [w, w])))
  let field := fun k => if passed then via "t" [.field k] else at_ "t" [.field k]
  let body : Body T := {
    params := if passed then [("t", "Top", .ref)] else []
    row := if passed then [rowWrites "t"] else []
    locals := (if passed then [] else [("t", "Top", .own)]) ++
      [("more", "bool", .own), ("cur", "Slots<E>", .ref), ("taken", "E", .own), ("r", "E", .ref)]
    nodes := [
      nd ((if passed then [] else [init]) ++ [.init "more" (.leaf (lit (bool true)))]) [1],
      nd [.formRef "cur" (field 0)] [2],
      nd [.branch (B "more")] [3, 5],
      nd [.formRef "cur" (field 1)] [4],
      nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
      nd [.pop (via "cur") "taken"] [6],
      nd [.formRef "r" (via "cur" [.index "Slots<E>" (.at i)])] [7],
      nd [.scopeExit [["t", "more", "cur", "taken", "r"]]] [8],
      nd [if passed then retUnit else retStatus 0] []] }
  if passed then
    { prog := [{ locals := [("t", "Top", .own)], nodes := [
        nd [init] [1], nd [.call 1 [.ref (B "t")] [B "t"] none false] [2],
        nd [.scopeExit [["t"]]] [3], nd [retStatus 0] []] }, body] }
  else { prog := [body] }

/-- The final selection and the shape premises, tested apart from fit.
The actual reference names the expected slot even when it is empty. -/
def slotAfterTakeFit (passed : Bool) (i : Nat) : Option (Bool × Bool × Bool) := do
  let L := slotAfterTake passed i
  let fn := if passed then 1 else 0
  guard (premisesHold L && entryHasNoParameter L.prog && coveredAt L fn 6 "cur")
  finalFit L L.pr fn 6 "r" ((Place.binding oneAct "t").below [1, Layout.slots, i])

#eval expectEq "local slot after take" (slotAfterTakeFit false 0) (some (true, true, true))
#eval expectEq "local last slot after take" (slotAfterTakeFit false 1) (some (true, false, false))
#eval expectEq "passed slot after take" (slotAfterTakeFit true 0) (some (true, true, true))
#eval expectEq "passed last slot after take" (slotAfterTakeFit true 1) (some (true, false, false))

/-- The occupied offset realizes every step. The vacant one fails
realization at its formation, though its address exists [OP-4]. -/
def checkSlotAfterTake (passed : Bool) (i : Nat) : IO Unit := do
  let r := checkRun (slotAfterTake passed i)
  let fn := if passed then 1 else 0
  let label := s!"function {fn} slot {i} after take"
  expectEq label r.exit (some 0)
  expectNone label (r.of "CapturesKept")
  expectEq label r.rowStatements []
  expectEq label (r.of "realizes") (if i == 0 then [] else [s!"function {fn} node 6: what it leaves"])

#eval checkSlotAfterTake false 0
#eval checkSlotAfterTake false 1
#eval checkSlotAfterTake true 0
#eval checkSlotAfterTake true 1

/-- Form the reference to slot zero before taking slot one [OP-10].
Both locations use the cursor's target identity. The length write passes
the prefix tests for both, but only the cursor survives the take. -/
private def slotBeforeTake : Option (List (Bool × Bool × Bool)) := do
  let original := slotAfterTake false 0
  let [body] := original.prog | none
  let nodes := body.nodes.set 5 (nd [.formRef "r" (via "cur" [.index "Slots<E>" 0])] [6])
  let L := { original with prog := [{ body with nodes := nodes.set 6 (nd [.pop (via "cur") "taken"] [7]) }] }
  let report := checkRun L
  guard (premisesHold L && realizedThroughout report && report.exit == some 0 && report.rowStatements.isEmpty)
  let (m, f, .ok _ es _) ← stepAt L (0, 6) | none
  let (st, _) ← rootFrame m
  let steps := rowAccesses st.reach f.point (L.rowAt f.point f.act) m.store (RowEvent.accesses es).length
  -- The length write follows the consumption, and the result binding follows it.
  let x ← steps.reverse[1]?
  let some (.ref q) := x.before.root? (.binding f.act "cur") | none
  let some (.ref first) := x.before.root? (.binding f.act "r") | none
  guard (first == q.below [Layout.slots, 0] &&
    steps.any fun y => y.access.kind == .consume && y.access.place == q.below [Layout.slots, 1])
  guard (x.access.kind == .write && x.access.place == q.below [Layout.len])
  let [.cover anchor id suf crossed] := locationsAt L 6 "cur" | none
  -- Local comparisons in this store. Only the cursor is actually bound
  -- with this location. Pair its cover with a slot and an empty range to
  -- test what the anchor alone can establish, independently of survival.
  let (c, _, _) ← nodeAt? cells L.prog L.pr 0 6
  let cursor : Loc T := .cover anchor id suf crossed
  let G : TargetMap := fun k => if k == id then some (.one q) else none
  let atWindow := fun w : RowSelection T =>
    keepsTests st.id (m.originOf st.id) { kind := .write, place := q } w
  guard (!mayProperPrefix cells c.proves cursor cursor && !intoWindow c "Slots<E>" cursor cursor &&
    cursor.readsBelow cells Sym.own x.before G (.ref q) && atWindow ⟨.ref q, [q], cursor⟩)
  let alternatives : List (RowSelection T) := [⟨.ref first, [first], cursor⟩, ⟨.range q.run [], [], cursor⟩]
  guard (alternatives.all fun w =>
    locHolds cells Sym.own x.before f.act cursor w.targets w.held.base &&
    !cursor.readsBelow cells Sym.own x.before G w.held &&
    keepsTests st.id (m.originOf st.id) x.access w && !atWindow w &&
    !slotWordsKept cells x.before (frameTypes L st.frames x.before) x.access w)
  ["cur", "r"].mapM fun name => do
    let [loc] := locationsAt L 6 name | none
    let .cover _ other _ _ := loc | none
    guard (id == other && validAt L 0 6 name)
    let held ← x.before.root? (.binding f.act name)
    let ts ← held.targets
    let w : RowSelection T := ⟨held, ts, loc⟩
    return (keepsTests st.id (m.originOf st.id) x.access w,
      slotWordsKept cells x.before (frameTypes L st.frames x.before) x.access w, validAt L 0 7 name)

#eval expectEq "shared target at end take: prefix tests, slot words, validity"
  slotBeforeTake (some [(true, true, true), (true, false, false)])

/-! #### A window above a reached entry target, in an output store alone

Exempting the slot can hide a disagreement with the length. The store
alone does not say whether the slot was below the length on entry. -/

def windowAboveEntry (n : Nat) : Option Bool := do
  let outer : ActId := ([], 1)
  let w := Place.binding outer "w"
  let slot := w.below [Layout.slots, 0]
  let b : Body T := {
    params := [("p", "u64", .ref)]
    row := [rowReads "p"]
    locals := [("r", "Slots<u64>", .ref)] }
  let s : Store := {
    roots := [(w.root, .owned (storage n 1 0 [some (u 7)])),
      (.binding oneAct (entryName "p"), .ref slot), (.binding oneAct "r", .ref w)]
    acts := [oneAct, outer] }
  let ty := fun root => if root == w.root then some "Slots<u64>" else none
  let holes := rowHoles s b oneAct []
  guard (holes == [slot] && entriesTyped cells s ty b oneAct && entryTargetsFit cells s b oneAct [] &&
    bindingTyped cells s ty oneAct "Slots<u64>" "r" && (Held.ref w).qualified cells s ty b { name := "r", targets := [] } &&
    heldFits cells s holes b "r" (.ref w))
  return heldFits cells s [] b "r" (.ref w)

#guard windowAboveEntry 1 == some true
#guard windowAboveEntry 0 == some false

/-! #### A reference formed at the entry target of a parameter the row does not reach

The second argument is a slot of the first. After the callee replaces the
whole window through `p`, the analysis holds `r` invalid. A place rooted
at `r`'s target bypasses that variable. The lowering has no source
spelling for such a root, so the row of the formation is given. A
formation's root is judged as a slot path's (`slotRootTyped` in `evTyped`), so
`callsTyped` refuses both programs [REF-1, EFF-1]; their runs meet every other
premise, and at the vacant slot the binding leaves a slot its window's
descriptor does not count filled (`RowBindingOccupied`), which the walk of the
row's event boundaries reports as `RowBoundarySelected` too. -/

def slotAtEntry (i : Nat) : Lowered :=
  let caller := paramUnderParam.low.prog.getD 0 {}
  let callee := paramUnderParam.low.prog.getD 1 {}
  let call := nd [.call 1 [.ref (B "w"), .ref (at_ "w" [.index "Slots<u64>" (.at i)])] [B "w"] none false] [2]
  let ref := nd [.formRef "s" ⟨.refParam "r", []⟩] [2]
  let slot := (Place.binding oneAct "w").below [Layout.slots, i]
  { prog := [{ caller with nodes := caller.nodes.set 1 call },
      { callee with locals := [("s", "u64", .ref)], nodes := callee.nodes.take 1 ++ [ref, nd [retUnit] []] }],
    patch := [((1, 1), fun _ => .write (Place.binding ([], 1) "s") (.ref slot) (.finish (.goto (1, 2))))] }

def slotAtEntryFit (i : Nat) : Option (Bool × Bool × Bool) := do
  let L := slotAtEntry i
  guard (judgedPremisesHold L && !validAt L 1 1 "r")
  finalFit L L.pr 1 1 "s" ((Place.binding oneAct "w").below [Layout.slots, i])

#eval expectEq "direct entry target, retained slot" (slotAtEntryFit 0) (some (false, true, true))
#eval expectEq "direct entry target, vacant slot" (slotAtEntryFit 1) (some (false, false, false))
#eval expectEq "direct entry target, runs" ([0, 1].map fun i =>
    let r := checkRun (slotAtEntry i)
    (r.exit, realizedThroughout r, r.rowStatements))
  [(some 0, true, []), (some 0, true, [("RowBindingOccupied", "function 1 node 1: s"),
    ("RowBoundarySelected", "function 1 node 1: s")])]
#eval expectEq "direct entry target, premises missed" ([0, 1].map fun i => premisesMissed (slotAtEntry i))
  [["callsTyped"], ["callsTyped"]]

/-- A write of a window's `len` while a cover selects its slot 1, the cover's
known prefix stopping above the slot, and while a cover's empty range has the
window as its base: REF-2's tests (`keepsTests`) and the words the selection
is read at (`wordsKept`) keep each selection, and `keepsAccess` keeps
neither. -/
def coverWordWrite : List (List Bool) :=
  let w := Place.binding oneAct "w"
  let slot := w.below [Layout.slots, 1]
  let s : Store := {
    roots := [(w.root, .owned (full [u 1, u 2])), (.binding oneAct "r", .ref slot)]
    acts := [oneAct] }
  let loc : Loc T := .cover (B "w") (0, "cur") [] false
  let write : Access := { kind := .write, place := w.below [Layout.len] }
  [(⟨.ref slot, [slot], loc⟩ : RowSelection T), ⟨.range w.run [], [], loc⟩].map fun sel =>
    [keepsTests [] [] write sel, wordsKept cells Sym.own s oneAct "r" write sel,
      keepsAccess cells Sym.own s (fun r => if r == w.root then some "Slots<u64>" else none) oneAct [] [] "r"
        write sel]

#eval expectEq "a window's len written under a cover's slot and range" coverWordWrite
  [[true, true, false], [true, true, false]]

/-- The control: the callee forms `s` at the entry target of `p`, which its
row writes, and the given row binds `s` to the window `w` the call passed. -/
def slotAtReachedEntry : Lowered :=
  let L := slotAtEntry 1
  let callee := L.prog.getD 1 {}
  let ref := nd [.formRef "s" ⟨.refParam "p", []⟩] [2]
  { L with
    prog := [L.prog.getD 0 {}, { callee with locals := [("s", "Slots<u64>", .ref)], nodes := callee.nodes.set 1 ref }],
    patch := [((1, 1), fun _ =>
      .write (Place.binding ([], 1) "s") (.ref (Place.binding oneAct "w")) (.finish (.goto (1, 2))))] }

#eval expectEq "reached entry target, premises, run and final fit"
  (premisesMissed slotAtReachedEntry, judgedPremisesHold slotAtReachedEntry,
    (let r := checkRun slotAtReachedEntry; (r.exit, realizedThroughout r, r.findings)),
    finalFit slotAtReachedEntry slotAtReachedEntry.pr 1 1 "s" (Place.binding oneAct "w"))
  (([] : List String), true, (some 0, true, ([] : List Finding)), some (false, true, true))

-- A valid reference rooted at an own-mode binding the state holds dead, the
-- same state with the binding live, and with the reference invalid
-- (`stateRootFaults`, `ValidRootsLive`).
#eval expectEq "a valid reference at a dead own-mode binding"
  (let b : Body T := { locals := [("x", "u64", .own), ("r", "u64", .ref)] }
   let h : Holder T := { name := "r", targets := [.path (B "x")] }
   [stateRootFaults 0 b { holders := [h] }, stateRootFaults 0 b { live := ["x"], holders := [h] },
    stateRootFaults 0 b { holders := [{ h with invalid := some "moved" }] }])
  [["function 0: r at x"], [], []]

/-- This malformed graph dereferences an owned binding, bypassing the
normal use of its liveness at formation. The next event makes the root
live, so neither endpoint exposes the bad intermediate state. -/
def interiorDeadRoot : Lowered :=
  { prog := [{ locals := [("x", "u64", .own), ("r", "u64", .ref)],
               nodes := [nd [.formRef "r" (via "x"), .init "x" (.leaf (lit (u 0)))] []] }] }

#guard !(programFormed cells interiorDeadRoot.pr interiorDeadRoot.prog)
#eval expectEq "dead root only after the first event, node endpoints" (deadRooted interiorDeadRoot) []
#eval expectEq "dead root only after the first event, all prefixes" (rootFaults cells interiorDeadRoot)
  ["function 0: r at x"]

/-! #### An empty slice and a second name for it

A window type has an element type but cannot name the slice, even with no
elements to check. The final selection's `qualified` conjunct asks the
range kind of the alias's own declaration. -/

def emptyAlias (first second : T) : Lowered := {
  prog := [{ nodes := [
    nd [.call 1 [.own (lit (full [u 7]))] [] none false] [1], nd [retStatus 0] []] },
    { params := [("a", "Array<u64>", .own)], locals := [("r", first, .ref), ("s", second, .ref)],
      nodes := [nd [.formRange "r" (B "a") 0 0, .formRef "s" (via "r")] [1], nd [retUnit] []] }]
  facts := [(1, .le 0 0), (1, .leLen 0 (B "a"))] }

/-- The premises missed, whether every step realizes its node, the alias's
`qualified` conjunct and its fit. -/
def emptyAliasFit (first second : T) : Option (List String × Bool × Bool × Bool) := do
  let L := emptyAlias first second
  guard (judgedPremisesHold L && factsHoldAt L (fun _ => true) && agreesIn L (1, 0) (fun _ s => s))
  let (m, f, .ok s es _) ← stepAt L (1, 0) | none
  let (st, _) ← rootFrame m
  let b ← L.prog[1]?
  let some out ← (analyzeBody cells (L.pr 1) b).pass.outs[0]? | none
  let h ← out.holders.find? (·.name == "s")
  let [loc] := h.targets | none
  let w := Held.range (Place.binding f.act "a").run []
  let ty := frameTypes L st.frames s
  guard (h.invalid.isNone && fitsIn cells s b f.act [] out &&
    selectedIn cells Sym.own s (m.afterRow st.id s es).trace ty b f.act [] h ⟨w, [], loc⟩)
  return (premisesMissed L, realizedThroughout (checkRun L), w.qualified cells s ty b h,
    heldFits cells s [] b "s" w)

#eval expectEq "empty slice and alias" (emptyAliasFit "Range<u64>" "Range<u64>") (some ([], true, true, true))
#eval expectEq "window at alias" (emptyAliasFit "Range<u64>" "Slots<u64>")
  (some (["callsTyped"], false, false, false))
#eval expectEq "window at formation" (emptyAliasFit "Slots<u64>" "Range<u64>")
  (some (["callsTyped"], false, true, true))
#eval expectEq "window at both" (emptyAliasFit "Slots<u64>" "Slots<u64>")
  (some (["callsTyped"], false, false, false))

/-! #### A payload below a cover after rebinding the scrutinee

On entry to node 5, p names field 0. The loop may have moved cur to
field 1. The first binding copies cur into p and the second uses p's
first variant. The two windows have the same length and element type
but different slot maps. -/

def choiceAfterRebind (moveCursor : Bool) : Lowered :=
  let left := strct [storage 1 2 0 [some (u 7), none]]
  let right := Owned.agg false 1 (.full (storage 1 2 1 [none, some (u 7)]) .nil)
  { prog := [{
      locals := [("t", "ChoicePair", .own), ("more", "bool", .own),
        ("cur", "SlotChoice", .ref), ("p", "SlotChoice", .ref), ("r", "u64", .ref)],
      nodes := [
        nd [.init "t" (.leaf (lit (strct [left, right]))),
          .init "more" (.leaf (lit (bool moveCursor)))] [1],
        nd [.formRef "p" (at_ "t" [.field 0]), .formRef "cur" (at_ "t" [.field 0])] [2],
        nd [.branch (B "more")] [3, 5],
        nd [.formRef "cur" (at_ "t" [.field 1])] [4],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 2),
        nd [.formRef "p" (via "cur"), .formRef "r" (via "p" [.payload 0 0, .index "Slots<u64>" 0])] [6],
        nd [.scopeExit [["t", "more", "cur", "p", "r"]]] [7],
        nd [retStatus 0] []] }],
    facts := [(0, .variant (via "p") 0)] }

/-- The lowering lists facts per function. The judgments get the answer
only at the node where the fact holds, `stepRealizes` included. -/
def choiceAtNode (L : Lowered) (fn j : Nat) (q : Query T) : Bool :=
  j == 5 && L.pr fn j q

def choiceFit (moveCursor : Bool) : Option (Bool × Bool × Bool) := do
  let L := choiceAfterRebind moveCursor
  let pr := choiceAtNode L
  guard (premisesHold L && entryHasNoParameter L.prog && factsHoldAt L (· == 5) &&
    accepted cells pr L.prog && programFormed cells pr L.prog && programArgsApart cells pr L.prog &&
    tailArgsFromParams cells pr L.prog && rowsCover cells pr L.prog && refArgsApart cells pr L.prog)
  finalFit L pr 0 5 "r" ((Place.binding oneAct "t").below [if moveCursor then 1 else 0, 0, Layout.slots, 0])

/-- The points whose step does not realize its node under `choiceAtNode`. -/
def choiceMissed (moveCursor : Bool) : List Pt :=
  let L := choiceAfterRebind moveCursor
  (machinesFrom L 400 (Machine.start L) []).filterMap fun (m, vals) => do
    let (st, f) ← rootFrame m
    guard st.pending.isEmpty
    let res := execRow st.reach (L.rowAt f.point f.act) m.store []
    guard (!stepRealizes cells (valOf vals f.act) L.prog { node := fun p => some p } (choiceAtNode L) 0 f.point.2
      m.store f.act (rowStoreBefore L m st f) st.frames res)
    return f.point

#guard [false, true].all fun moveCursor =>
  let r := checkRun (choiceAfterRebind moveCursor)
  r.exit == some 0 && (r.of "CapturesKept").isEmpty && r.rowStatements.isEmpty
#eval expectEq "alias of the first variant" (choiceFit false) (some (true, true, true))
#eval expectEq "alias of the other variant" (choiceFit true) (some (true, false, false))
#eval expectEq "selected variant after rebinding" (choiceMissed false) []
#eval expectEq "wrong variant after rebinding" (choiceMissed true) [(0, 5)]

/-! #### A window passed to a parameter the row does not reach, over a reached slot

The caller passes `&w` to `p`, which the callee's row does not name, and
`&w[1]` to `s`, which it writes. The callee forms `r = &p^` and writes
through `s`, in one node or in two. The final selection of `r` lies outside
the activation, under no reached entry target, and the reached target of
`s` lies strictly inside it, so only the slot is a row hole. -/

def windowOverSlot (sameNode : Bool) : Lowered :=
  let slot := at_ "w" [.index "Slots<u64>" 1]
  let form : Ev T := .formRef "r" (via "p")
  let write : Ev T := .assign (via "s") (.leaf (lit (u 9)))
  { prog := [{
      locals := [("w", "Slots<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.ref (B "w"), .ref slot] [slot] none false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Slots<u64>", .ref), ("s", "u64", .ref)], row := [rowWrites "s"],
      locals := [("r", "Slots<u64>", .ref)],
      nodes := (if sameNode then [nd [form, write, .scopeExit []] [1]]
        else [nd [form] [1], nd [write, .scopeExit []] [2]]) ++
        [nd [.scopeExit [["r"]]] [if sameNode then 2 else 3], nd [retUnit] []] }] }

/-- The places of a step's row holes (`rowHoles`). -/
def holesAt (L : Lowered) (pt : Pt) : Option (List Place) := do
  let (m, f, .ok _ _ ctl) ← stepAt L pt | none
  let b ← L.prog[pt.1]?
  return rowHoles m.store b f.act ctl.pendingDest

#eval expectEq "window over a reached slot, premises"
  ([false, true].map fun s => (judgedPremisesHold (windowOverSlot s), premisesMissed (windowOverSlot s)))
  [(true, []), (true, [])]
#eval expectEq "window over a reached slot, runs" ([false, true].map fun s =>
    let r := checkRun (windowOverSlot s)
    (r.exit, realizedThroughout r, r.findings.take 6)) [(some 0, true, []), (some 0, true, [])]
#guard [false, true].all fun s =>
  holesAt (windowOverSlot s) (1, if s then 0 else 1) == some [(Place.binding oneAct "w").below [Layout.slots, 1]]
#eval expectEq "window over a reached slot, final fit" ([false, true].map fun s =>
    finalFit (windowOverSlot s) (windowOverSlot s).pr 1 (if s then 0 else 1) "r" (Place.binding oneAct "w"))
  [some (false, true, true), some (false, true, true)]

/-! ## Row histories against a model of the values the bindings hold

Every sequence of up to three row events that contains an exchange or a write
is followed by one formation, and the row is judged once for each entry fact
about one binding's storage. The model follows each binding to the entry binding whose
value it holds: an exchange moves the values, an overwrite or a call that
writes a length leaves no entry value, and an element write leaves the value
and its length. A bound is derivable at the formation exactly where its fact
is about the entry value that the formed place holds [REF-4, OP-4]. A bound
the history does not make derivable must be refused, and one it makes
derivable through the binding's own name must be accepted. -/

private inductive XOp where
  | swap (x y : String)
  | swapVia (x : String)
  | overwrite (x : String)
  | grow (x : String)
  | touch (x : String)
  | rebind (x : String)

private def XOp.ev : XOp → Ev T
  | .swap x y => .swap (B x) (B y)
  | .swapVia x => .swap (via "s") (B x)
  | .overwrite x => .assign (B x) (.leaf (lit (full [u 1, u 2])))
  | .grow x => .call 1 [.ref (B x)] [at_ x [.measure Layout.len]] none false
  | .touch x => .call 1 [.ref (B x)] [at_ x [.index "Array<u64>" 0]] none false
  | .rebind x => .formRef "s" (B x)

private def XOp.label : XOp → String
  | .swap x y => s!"swap {x} {y}"
  | .swapVia x => s!"swap s^ {x}"
  | .overwrite x => s!"overwrite {x}"
  | .grow x => s!"grow {x}"
  | .touch x => s!"touch {x}"
  | .rebind x => s!"s := {x}"

private def XOp.exchanges : XOp → Bool
  | .swap .. | .swapVia _ => true
  | _ => false

private def XOp.writes : XOp → Bool
  | .overwrite _ | .grow _ | .touch _ => true
  | _ => false

/-- The entry binding each binding holds, and the binding `s` names. -/
private structure XModel where
  held : List (String × Option String)
  ptr : String
  /-- The bindings whose value an exchange moved. -/
  moved : List String := []
  /-- Whether the row bound `s` again. -/
  rebound : Bool := false

private def xSwapHeld (held : List (String × Option String)) (x y : String) :
    List (String × Option String) :=
  held.map fun (n, v) =>
    if n == x then (n, (held.lookup y).getD none)
    else if n == y then (n, (held.lookup x).getD none) else (n, v)

private def XModel.apply (m : XModel) : XOp → XModel
  | .swap x y => { m with held := xSwapHeld m.held x y, moved := x :: y :: m.moved }
  | .swapVia x =>
    if m.ptr == x then m
    else { m with held := xSwapHeld m.held m.ptr x, moved := m.ptr :: x :: m.moved }
  | .overwrite x | .grow x =>
    { m with held := m.held.map (fun (n, v) => (n, if n == x then none else v)),
             moved := m.moved.filter (· != x) }
  | .touch _ => m
  | .rebind x => { m with ptr := x, rebound := true }

private def xSequences {α : Type} (ops : List α) : List (List α) :=
  [[]] ++ ops.map (fun o => [o]) ++ ops.flatMap (fun o => ops.map fun p => [o, p]) ++
    ops.flatMap fun o => ops.flatMap fun p => ops.map fun q => [o, p, q]

/-- The histories that exchange or write, which the row's entry facts do not
describe at the formation; a row that only binds a reference again is no
history of this audit. -/
private def xWriting (ops : List XOp) : List (List XOp) :=
  (xSequences ops).filter fun (s : List XOp) => s.any fun o => o.exchanges || o.writes

/-- A target is a formation and the binding whose held value it reads; a fact
is a query, the entry binding it is about and whether a bound derivable from
it must be accepted. The result lists the bounds accepted without being
derivable and those derivable that were refused. -/
private def xAudit (body : Body T) (entry : AState T) (ops : List XOp)
    (targets : List (String × Ev T × (XModel → String)))
    (facts : List (String × Query T × String × Bool)) (extra : List (Query T))
    (start : List String) (ptr : String) (always : Bool := true) : List String × List String :=
  let found := (xWriting ops).flatMap fun (seq : List XOp) =>
    let model := seq.foldl XModel.apply
      { held := start.map fun v => (v, some v), ptr := ptr }
    targets.flatMap fun (tl, form, reads) => facts.filterMap fun (fl, q, entryVar, strict) =>
      let rules := exchangeRowRules body entry (extra ++ [q]) (seq.map XOp.ev ++ [form])
      let accepted := rules.isEmpty
      let held := (model.held.lookup (reads model)).getD none
      let derivable := held == some entryVar
      -- A subscript or page bound is asked of the entry facts only where an
      -- exchange moved the value, a write ended it or the row bound its
      -- reference again, whose entry fact is about another target; elsewhere
      -- the bound at the row's entry binds.
      let derivable := if always then derivable
        else held.isSome && (!(model.moved.contains (reads model) || model.rebound) || derivable)
      let msg := s!"{seq.map XOp.label} then {tl} on the fact about {fl}: {rules}"
      if accepted && !derivable then some (true, msg)
      else if !accepted && derivable && strict then some (false, msg)
      else none
  ((found.filter (·.1)).map (·.2), (found.filter (!·.1)).map (·.2))

private def xSplit (found : List (Bool × String)) : List String × List String :=
  ((found.filter (·.1)).map (·.2), (found.filter (!·.1)).map (·.2))

private def xAuditCheck (label : String) (audit : List String × List String) : IO Unit := do
  expectEq (label ++ ": bounds accepted that no entry fact gives") (audit.1.take 5) []
  expectEq (label ++ ": derivable bounds refused") (audit.2.take 5) []

private def xPlain : List XOp :=
  [.swap "a" "b", .swap "b" "a", .swap "b" "c", .swap "a" "c", .overwrite "a", .grow "b", .touch "c"]

private def xPlainOther : List XOp :=
  [.swap "c" "b", .swap "c" "a", .overwrite "c", .grow "a", .touch "b", .overwrite "b", .swap "a" "b"]

private def xDirect (form : String → Ev T) : List (String × Ev T × (XModel → String)) :=
  ["a", "b", "c"].map fun t => (t, form t, fun _ => t)

private def xFacts (q : RPlace T → Query T) : List (String × Query T × String × Bool) :=
  ["a", "b", "c"].map fun v => (v, q (B v), v, true)

private def xRange (t : String) : Ev T := .formRange "slice" (B t) 2 2
private def xIndex (t : String) : Ev T := .formRef "item" (at_ t [.index "Array<u64>" 0])

#eval do
  for ops in [xPlain, xPlainOther] do
    xAuditCheck "slice after exchanges" (xAudit exchangeRowBody exchangeRowEntry ops
      (xDirect xRange) (xFacts fun p => .leLen 2 p) [.le 2 2] ["a", "b", "c"] "a")
    xAuditCheck "subscript after exchanges" (xAudit exchangeRowBody exchangeRowEntry ops
      (xDirect xIndex) (xFacts fun p => .ltLen 0 p) [] ["a", "b", "c"] "a" false)

private def xHolderOps : List XOp :=
  [.swap "a" "b", .swap "b" "c", .swapVia "c", .swapVia "b", .rebind "b", .rebind "c",
    .overwrite "a", .grow "c"]

private def xHolderFacts (q : RPlace T → Query T) : List (String × Query T × String × Bool) :=
  [("a", q (B "a"), "a", false), ("b", q (B "b"), "b", true), ("c", q (B "c"), "c", true),
    ("s^", q (via "s"), "a", false)]

#eval do
  xAuditCheck "slice through a reference after exchanges and rebinding"
    (xAudit exchangeRowBody exchangeRowEntry xHolderOps
      [("via s", .formRange "slice" (via "s") 2 2, fun m => m.ptr)] (xHolderFacts fun p => .leLen 2 p)
      [.le 2 2] ["a", "b", "c"] "a")
  xAuditCheck "subscript through a reference after exchanges and rebinding"
    (xAudit exchangeRowBody exchangeRowEntry xHolderOps
      [("via s", .formRef "item" (via "s" [.index "Array<u64>" 0]), fun m => m.ptr)]
      (xHolderFacts fun p => .ltLen 0 p) [] ["a", "b", "c"] "a" false)

private def xPagedBody : Body T :=
  { locals := [("x1", "Paged<u64>", .own), ("x2", "Paged<u64>", .own), ("x3", "Paged<u64>", .own),
      ("slice", "Range<u64>", .ref)] }

private def xPagedEntry : AState T := { live := ["x1", "x2", "x3"] }

#eval do
  let names := ["x1", "x2", "x3"]
  let ops : List XOp := [.swap "x1" "x2", .swap "x2" "x1", .swap "x2" "x3", .swap "x1" "x3",
    .overwrite "x1", .grow "x2"]
  xAuditCheck "page selection after exchanges"
    (xAudit xPagedBody xPagedEntry ops
      (names.map fun t => (t, .formRef "slice" (at_ t [.page "Paged<u64>" 0]), fun _ => t))
      (names.map fun v => (v, .ltPageCount "Paged<u64>" 0 (B v), v, true)) [] names "x1" false)

#eval do
  let rules := fun (fact : String) (events : List (Ev T)) =>
    exchangeRowRules exchangeRowBody exchangeRowEntry [.le 2 2, .leLen 2 (B fact)] events
  expectEq "the audit's own reading of one exchange, one formation"
    (rules "a" [.swap (B "a") (B "b"), xRange "a"], rules "b" [.swap (B "a") (B "b"), xRange "a"])
    (["REF-4"], [])
  expectEq "the audit's sequences"
    ((xWriting xPlain).length, (xSequences xHolderOps).length)
    (399, 1 + 8 + 64 + 512)

private inductive PairOp where
  | whole
  | swap (p q : String × Nat)
  | overwrite (p : String × Nat)

private def pairSlot (s : String × Nat) : RPlace T := at_ s.1 [.field s.2]
private def pairName (s : String × Nat) : String := s!"{s.1}.{s.2}"

private def PairOp.ev : PairOp → Ev T
  | .whole => .swap (B "pa") (B "pb")
  | .swap p q => .swap (pairSlot p) (pairSlot q)
  | .overwrite p => .assign (pairSlot p) (.leaf (lit (full [u 1, u 2])))

private def PairOp.label : PairOp → String
  | .whole => "swap pa pb"
  | .swap p q => s!"swap {pairName p} {pairName q}"
  | .overwrite p => s!"overwrite {pairName p}"

private def PairOp.apply (held : List ((String × Nat) × Option (String × Nat))) :
    PairOp → List ((String × Nat) × Option (String × Nat))
  | .whole => held.map fun (k, _) =>
      (k, (held.lookup ((if k.1 == "pa" then "pb" else "pa"), k.2)).getD none)
  | .swap p q => held.map fun (k, v) =>
      if k == p then (k, (held.lookup q).getD none)
      else if k == q then (k, (held.lookup p).getD none) else (k, v)
  | .overwrite p => held.map fun (k, v) => (k, if k == p then none else v)

/- The exchange of whole pairs and of their fields moves each field's value,
so a formation over one field is derivable only from the entry fact about the
field whose value it now holds. -/
#eval do
  let slots : List (String × Nat) := [("pa", 0), ("pa", 1), ("pb", 0), ("pb", 1)]
  let body : Body T := { exchangeRowBody with locals := exchangeRowBody.locals ++
    [("pa", "ArrayPair", BindMode.own), ("pb", "ArrayPair", BindMode.own)] }
  let entry : AState T := { exchangeRowEntry with live := "pa" :: "pb" :: exchangeRowEntry.live }
  let ops : List PairOp := [.whole, .swap ("pa", 0) ("pb", 0), .swap ("pa", 0) ("pa", 1),
    .swap ("pb", 1) ("pa", 1), .swap ("pa", 0) ("pb", 1), .overwrite ("pb", 0)]
  let found : List (Bool × String) :=
    ((xSequences ops).filter fun (s : List PairOp) => !s.isEmpty).flatMap fun (seq : List PairOp) =>
    let held := seq.foldl PairOp.apply (slots.map fun s => (s, some s))
    slots.flatMap fun t => slots.filterMap fun v =>
      let rules := exchangeRowRules body entry [.le 2 2, .leLen 2 (pairSlot v)]
        (seq.map PairOp.ev ++ [Ev.formRange "slice" (pairSlot t) 2 2])
      let derivable := ((held.lookup t).getD none) == some v
      let msg := s!"{seq.map PairOp.label} then {pairName t} on the fact about {pairName v}: {rules}"
      if rules.isEmpty && !derivable then some (true, msg)
      else if !rules.isEmpty && derivable then some (false, msg)
      else none
  xAuditCheck "field slice after exchanges" (xSplit found)

/- A call that writes a length ends the entry fact about it before the
formation, whether or not an exchange is in the row [REF-4]. -/
#eval do
  let rules := fun (events : List (Ev T)) =>
    exchangeRowRules exchangeRowBody exchangeRowEntry [.le 2 2, .leLen 2 (B "a")] events
  expectEq "a length-writing call then a slice"
    (rules [XOp.ev (.grow "a"), xRange "a"], rules [XOp.ev (.swap "b" "c"), XOp.ev (.grow "a"), xRange "a"])
    (["REF-4"], ["REF-4"])
  expectEq "an element write or a write elsewhere then a slice"
    (rules [XOp.ev (.touch "a"), xRange "a"], rules [XOp.ev (.grow "b"), xRange "a"])
    ([], [])

/- The subscript and the page selection read the length as well [OP-4]. An
overwrite or a call that writes the length ends the entry bound, while an
element write or a write elsewhere leaves it. -/
#eval do
  let rules := fun (events : List (Ev T)) =>
    exchangeRowRules exchangeRowBody exchangeRowEntry [.ltLen 0 (B "a")] events
  expectEq "a length-writing call or an overwrite then a subscript"
    (rules [XOp.ev (.grow "a"), xIndex "a"], rules [XOp.ev (.overwrite "a"), xIndex "a"],
      rules [XOp.ev (.touch "a"), xIndex "a"], rules [XOp.ev (.grow "b"), xIndex "a"])
    (["OP-4"], ["OP-4"], [], [])
  let paged := fun (events : List (Ev T)) =>
    exchangeRowRules xPagedBody xPagedEntry [.ltPageCount "Paged<u64>" 0 (B "x1")] events
  let page : Ev T := .formRef "slice" (at_ "x1" [.page "Paged<u64>" 0])
  expectEq "a length-writing call then a page selection"
    (paged [XOp.ev (.grow "x1"), page], paged [XOp.ev (.grow "x2"), page])
    (["OP-4"], [])

/-- An end take in the row instead of an exchange. No reference or index read
separates the take, and the entry bound at `s` stops describing it. -/
private def sliceAfterTake (unrelated : Bool := false) : Lowered :=
  { prog := [{
      locals := [("s", "Slots<u64>", .own), ("o", "Slots<u64>", .own), ("y", "u64", .own),
        ("z", "Range<u64>", .ref)],
      nodes := [
        nd [.init "s" (.leaf (lit (full [u 1, u 2]))), .init "o" (.leaf (lit (full [u 3, u 4])))] [1],
        nd [.pop (B (if unrelated then "o" else "s")) "y", .formRange "z" (B "s") 2 2] [2],
        nd [.scopeExit [["s", "o", "y", "z"]]] [3],
        nd [retStatus 0] []] }],
    facts := [(0, .le 2 2)], nodeFacts := [((0, 1), .leLen 2 (B "s"))] }

#eval do
  let observe := fun (L : Lowered) => (premisesBesideAcceptance L, factsHoldAt L (fun _ => true),
    rejectionsOf L, (checkRun L).of "realizes")
  let taken := sliceAfterTake false
  let (ok, holds, rejected, unrealized) := observe taken
  expectEq "a slice after an end take of its base, with no exchange in the row"
    (ok, holds, rejected, !unrealized.isEmpty) (true, true, ["REF-4 at node 1"], true)
  let other := sliceAfterTake true
  expectEq "a slice after an end take of another window"
    (observe other, rangeLenAfter other (0, 1) "z") ((true, true, [], []), some 0)

/-- The writer and a reader of a nested field exchange elements at
transfer [FN-10, EFF-5]. Compare each pair in its own activation.
The value argument occupies index one even though it has no row. -/
private def crossedRangeRows : List Bool :=
  let base := Place.binding ([], 1) "xs"
  let x := base.below [Layout.slots, 0]
  let y := base.below [Layout.slots, 1]
  let root := Root.binding oneAct
  let arg := fun i => root (tempName "arg" i)
  let s : Store := { roots := [
    (root (entryName "p"), .range base.run [x, y]), (arg 0, .range base.run [x]),
    (root (entryName "q"), .ref y), (arg 2, .ref x),
    (root (entryName "r"), .ref x), (arg 3, .ref y)] }
  let b : Body T := {
    params := [("p", "Range<Outer>", .ref), ("flag", "bool", .own),
      ("q", "Outer", .ref), ("r", "Outer", .ref)]
    row := [rowWrites "q", rowReads "r" [.field 0, .field 0], rowReads "p" [.measure Layout.len]] }
  let apart := fun store => rowsApartHeld store b oneAct
  let writes := fun steps => writeEntryPlaces s { b with row := [rowWrites "p" steps] } oneAct
  [apart s, apart (s.setRoot (arg 3) (some (.ref x))),
    apart (s.setRoot (root (entryName "r")) (some (.ref y))),
    rowsApartHeld (s.setRoot (arg 0) none) { b with row := [rowWrites "q", rowReads "p"] } oneAct,
    writes [] == [x, y, x], writes [.measure Layout.len] == []]

#eval expectEq "captured length, crossed nested reads and exact range writes [REF-4]"
  crossedRangeRows [true, false, false, false, true, true]

/-- Vary the saved bindings around the branch after the atomic scope
in atomicTwice. These are inputs to the realization predicate only.
An empty range still names the object through a nested base [REF-4].
Only the second parameter and second statement binding can conflict. -/
private def savedRangeState : Option (List Bool) := do
  let l := atomicTwice
  let (m, f, .ok _ events ctl) ← stepAt l (0, 7) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells l.prog l.pr 0 7
  let b := { c.body with
    params := [("p", "bool", .ref), ("q", "Range<u64>", .ref)]
    row := [rowReads "p", rowReads "q" [.measure Layout.len]]
    locals := ("w", "ArrayPair", .ref) :: c.body.locals
    nodes := c.body.nodes ++ [nd [.atomicBegin "w" (B "g") []] []] }
  let q : Place := ⟨.state ([], 0), []⟩
  let other : Place := ⟨.state ([1], 0), []⟩
  let saved := Root.binding f.act (entryName "q")
  let plain := (m.store.setRoot (.binding f.act (entryName "p"))
    (some (.ref (Place.binding f.act "again")))).setRoot (.binding f.act "v") (some (.ref ⟨.state ([], 1), []⟩))
  let input := plain.setRoot saved (some (.range (q.below [1]).run []))
  let bind := fun (s : Store) act => s.setRoot (.binding act "w") (some (.ref q))
  let conflict := bind input f.act
  let foreign := bind input (1 :: f.act.1, f.act.2)
  let changed := conflict.setRoot saved (some (.range (other.below [1]).run []))
  let check := fun before after =>
    rowPassesAt (some ({ c with body := b }, a, node)) (nodeAt? cells l.prog l.pr) (valOf [] f.act) l.prog { node := some } 0 before
      f.act (fun _ => some before) st.frames (.ok after events ctl)
  return [check input input, check foreign foreign, check conflict input,
    check input changed, check changed conflict]

#eval expectEq "empty state range at two boundaries, strand identity and changed entry"
  savedRangeState (some [true, true, false, false, true])

/-- Keep the same stored state binding and the same recorded begin.
Only a still-valid holder excludes this begin [REF-2, SHARE-2]. -/
private def holderAtBegin : Option (List Bool) := do
  let l := atomicTwice
  let (m, f, .ok s events ctl) ← stepAt l (0, 3) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells l.prog l.pr 0 3
  let root := Root.binding f.act "v"
  let .ref q ← s.root? root | none
  let entry := m.store.setRoot root (some (.ref q))
  let h : Holder T := { name := "v", targets := [.path ⟨.state "v", []⟩] }
  let check := fun invalid =>
    let input := { a with holders := a.holders ++ [{ h with invalid := invalid }] }
    rowPassesAt (some (c, input, node)) (nodeAt? cells l.prog l.pr) (valOf [] f.act) l.prog { node := some } 0 entry f.act
      (stepStoreBefore l { m with store := entry }) st.frames (.ok s events ctl)
  return [check none, check (some "scope exit")]

#eval expectEq "valid and invalid state holder at a recorded begin"
  holderAtBegin (some [false, true])

/-! ## A captured length beside an element at self transfer (#1517)

The effect row of the next activation is compared at the self-call.
At the end of that node the argument temporaries hold its actuals.
The length of a range is captured once [REF-4, EFF-1]. -/

/-- The L4 graph declares a write of a range length. No operation changes
the captured length. The self-call passes the range and its first slot. -/
def tailLengthWrite : Lowered :=
  let slice := at_ "a" [.range "Array<u64>" 0 1]
  let exit : Ev T := .scopeExit [["more", "p", "q"]]
  { prog := [{
      locals := [("a", "Array<u64>", .own), ("x", "u64", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 7]))), .init "x" (.leaf (lit (u 9)))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref slice, .ref (B "x")]
          [slice.extend [.measure Layout.len]] none false] [2],
        nd [.scopeExit [["a", "x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "Range<u64>", .ref), ("q", "u64", .ref)],
      row := [rowReads "p", rowReads "q", rowWrites "p" [.measure Layout.len]],
      nodes := [
        nd [.branch (B "more")] [1, 3],
        nd [.call 1 [.own (lit (bool false)), .ref (via "p"), .ref (via "p" [.index "Range<u64>" 0])]
          [via "p" [.measure Layout.len]] none true, exit] [2],
        nd [.transfer 1 3] [],
        nd [exit] [4],
        nd [retUnit] []] }],
    nodeFacts := [((0, 1), .le 0 1), ((0, 1), .leLen 1 (B "a"))] }

/-- Read p.len, write q and r. Pass r for p, a slot of r or the
separate q for q, and an empty slice for r. Both choices have the
same caller facts. -/
def tailLengthRead (slot : Bool) : Lowered :=
  let emptySlice := at_ "a" [.range "Array<u64>" 0 0]
  let slice := at_ "a" [.range "Array<u64>" 0 1]
  let emptyStep := StepR.range "Range<u64>" 0 0
  let next := via "r" [emptyStep]
  let target := if slot then via "r" [.index "Range<u64>" 0] else via "q"
  let exit : Ev T := .scopeExit [["more", "p", "q", "r"]]
  let q : RPlace T := ⟨.refParam "q", []⟩
  let r : RPlace T := ⟨.refParam "r", []⟩
  { prog := [{
      locals := [("a", "Array<u64>", .own), ("x", "u64", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 7]))), .init "x" (.leaf (lit (u 9)))] [1],
        nd [.call 1 [.own (lit (bool true)), .ref emptySlice, .ref (B "x"), .ref slice]
          [B "x", slice] none false] [2],
        nd [.scopeExit [["a", "x"]]] [3],
        nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("p", "Range<u64>", .ref), ("q", "u64", .ref),
                 ("r", "Range<u64>", .ref)],
      row := [rowReads "p" [.measure Layout.len], rowWrites "q", rowWrites "r"],
      nodes := [
        nd [.branch (B "more")] [1, 3],
        nd [.call 1 [.own (lit (bool false)), .ref (via "r"), .ref target, .ref next]
          [target, next] none true, exit] [2],
        nd [.transfer 1 4] [],
        nd [.assign (via "q") (.leaf (lit (u 8))), exit] [4],
        nd [retUnit] []] }],
    nodeFacts := [((0, 1), .le 0 0), ((0, 1), .le 0 1), ((0, 1), .leLen 0 (B "a")),
      ((0, 1), .leLen 1 (B "a")), ((1, 1), .le 0 0), ((1, 1), .leLen 0 r),
      ((1, 1), .apart q (r.extend [.measure Layout.len])),
      ((1, 1), .apart q (r.extend [emptyStep])), ((1, 1), .apart (r.extend [emptyStep]) q)] }

/-- Check the incoming witnesses at the node explicitly.
All locations are exact and the graph uses only literal positions. -/
private def rowEntryInput (l : Lowered) (j : Nat) : Bool := Id.run do
  let some (m, f, .ok ..) := stepAt l (1, j) | return false
  let some (st, _) := rootFrame m | return false
  let some (c, a, node) := nodeAt? cells l.prog l.pr 1 j | return false
  let ty := frameTypes l st.frames m.store
  let val := valOf [] f.act
  return m.record && !races m.trace && !node.transfers &&
    (((analyzeBody cells (l.pr 1) c.body).pass.outs[j]?).bind id).isSome &&
    frameAgrees cells val m.store m.trace ty c.body f.act [] [] a &&
    targetsShared cells val m.store ty c.body f.act (fun _ => none) a &&
    l.nodeFacts.all fun (pt, ask) =>
      match ask with
      | .apart p q => pt == f.point && apartGround cells (l.pr 1 j) c.body val m.store f.act p q
      | _ => true

/-- Does the second reference argument point to the sole element
of the first one? Does a projected length select any machine place? -/
private def tailLengthTargets (l : Lowered) : Option (Bool × Bool) := do
  let (_, f, .ok s _ _) ← stepAt l (1, 1) | none
  let .range base [z] ← s.root? (.binding f.act (tempName "arg" 1)) | none
  let .ref q ← s.root? (.binding f.act (tempName "arg" 2)) | none
  return (q == z, (selStep cells (valOf [] f.act) s (.elems base [z]) (.measure Layout.len)).isSome)

private def checkTailLength (label : String) (l : Lowered) (same : Bool) : IO Unit := do
  let run := checkRun l
  expectEq label
    (rejectionsOf l, unformedNodes l, judgedPremisesHold l, premisesMissed l,
      entryHasNoParameter l.prog, factsHoldAt l (fun _ => true), rowEntryInput l 1,
      tailLengthTargets l, rowClauses l (1, 1), run.exit, run.findings)
    ([], [], true, [], true, true, true, some (same, false), some (true, true, true, true, true), some 0, [])

#eval checkTailLength "range length write with a slot read" tailLengthWrite true
#eval checkTailLength "range length read with a separate write" (tailLengthRead false) false
#eval checkTailLength "range length read with a slot write" (tailLengthRead true) true

/-- A bare range includes its slot. A captured length does not, but
replacing the enclosing value would also destroy the slot's position. -/
private def lengthComparisons : List Bool :=
  let z := pageRoot.below [Layout.slots, 0]
  let bare : RowPath := ⟨"p", []⟩
  let length : RowPath := ⟨"p", [.measure Layout.len]⟩
  let h := some heldPage
  let empty := some (Held.range pageRoot.run [])
  [rowApartFrom z h bare, rowApartFrom z h length, rowApartFrom pageRoot h length,
   rowApartFrom z empty bare, rowApartFrom pageRoot empty length,
   heldRowPlaces length h == [], heldRowPlaces bare h == [z],
   heldRowPlaces length (some (.ref pageRoot)) == [pageRoot.below [Layout.len]]]

#guard lengthComparisons == [false, true, false, true, true, true, true, true]

/-- Exercise the two pairs of roots separately. These are tests of the
frame clause only. A write of the enclosing object would destroy a slot
even if the compared read selected no storage. -/
private def rangeFrameCases (prepared : Bool) : List Bool :=
  let base := Place.binding ([], 0) "a"
  let z := base.below [Layout.slots, 0]
  let separate := Place.binding ([], 0) "x"
  let p := if prepared then tempName "arg" 0 else entryName "p"
  let q := if prepared then tempName "arg" 1 else entryName "q"
  let test := fun (es : List Place) (steps : List RowStep) (w : Place) =>
    let store : Store := { roots := [(.binding oneAct p, .range base.run es), (.binding oneAct q, .ref w)] }
    let b : Body T := {
      params := [("p", "Range<u64>", .ref), ("q", if w == base then "Array<u64>" else "u64", .ref)]
      row := [rowReads "p" steps, rowWrites "q"] }
    rowsApartHeld store b oneAct
  let len := [RowStep.measure Layout.len]
  [test [z] len z, test [z] len base, test [z] len separate, test [z] [] z,
    test [] [] z, test [] len z]

#guard rangeFrameCases false == [true, false, true, false, true, true]
#guard rangeFrameCases true == [true, false, true, false, true, true]

/-! ## The type of a reached state at another begin (#1517)

L4 checks the declared state type at the begin and the handle's shape
at the call. The draft excludes a second begin inside the first [SHARE-2].
The row result precedes the interpreter's test of that control. -/

def shadowStateType (mismatch : Bool) : Lowered :=
  let handle := if mismatch then "Shared<Ring<Shared>>" else "Shared"
  let state := if mismatch then "Ring<Shared>" else "u64"
  { prog := [{
      locals := [("h", "Shared", .own), ("v", "u64", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
        nd [.atomicBegin "v" (B "h") []] [2],
        nd [.call 1 [.own (mv (B "h")), .ref (via "v")] [] none false] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h"]]] [6],
        nd [retStatus 0] []] },
    { params := [("cell", handle, .own), ("p", "u64", .ref)],
      locals := [("w", state, .ref)],
      row := [rowReads "p"],
      nodes := [
        nd [.atomicBegin "w" (B "cell") []] [1],
        nd [.atomicEnd "w"] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [.scopeExit [["cell", "p"]]] [4],
        nd [retUnit] []] }] }

/-- The first binding's target stays fixed. Which declaration types it? -/
private def shadowTypes (l : Lowered) : Option (Option T × Option T × Bool) := do
  let (m, f, .ok s _ (.atomicBegin o _ _)) ← stepAt l (1, 0) | none
  let (st, _) ← rootFrame m
  let .ref p ← m.store.root? (.binding f.act (entryName "p")) | none
  return (frameTypes l st.frames m.store p.root, frameTypes l st.frames s p.root,
    p == ⟨.state o, []⟩ && s.root? (.binding f.act (entryName "p")) == some (.ref p))

/-- Read the original realization clauses even when the new one fails. -/
private def stateSourceChecks (l : Lowered) : Option (Bool × Bool × Bool × Bool) := do
  let (m, f, .ok s evs ctl) ← stepAt l (1, 0) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells l.prog l.pr 1 0
  let val := valOf [] f.act
  let before := rowStoreBefore l m st f
  return (stepActs c 1 l.prog { node := some } st.frames val m.store f.act before a node s evs ctl,
    stepLeaves c l.prog val m.store f.act before a node s evs ctl,
    rowSources c l.prog val m.store (frameTypes l st.frames) f.act before ⟨a, 0, 0, []⟩ node.evs,
    atomicSources c m.store s f.act a node (callersOutsideState (nodeAt? cells l.prog l.pr) { node := some } (st.frames.drop 1) m.store))

private def checkStateType (mismatch : Bool) : IO Unit := do
  let l := shadowStateType mismatch
  let run := checkRunUntil l (· == (1, 0))
  let after := if mismatch then "Ring<Shared>" else "u64"
  expectEq s!"state type at a second begin, different declarations = {mismatch}"
    (rejectionsOf l, unformedNodes l, judgedPremisesHold l, premisesMissed l,
      entryHasNoParameter l.prog, rowEntryInput l 0, shadowTypes l, rowClauses l (1, 0),
      stateSourceChecks l, run.of "realizes", run.stuck l)
    ([], [], true, [], true, true, some (some "u64", some after, true),
      some (true, true, true, !mismatch, !mismatch), some (true, true, true, false),
      ["function 1 node 0: atomic sources"] ++ (if mismatch then ["function 1 node 0: creation type"] else []),
      true)

#eval checkStateType false
#eval checkStateType true

/-- The same caller passes the state to a helper that reads it directly. -/
def readPassedState : Lowered :=
  let l := shadowStateType false
  let helper : Body T := {
    params := [("cell", "Shared", .own), ("p", "u64", .ref)],
    row := [rowReads "p"],
    nodes := [
      nd [.read (via "p")] [1],
      nd [.scopeExit [["cell", "p"]]] [2],
      nd [retUnit] []] }
  { l with prog := l.prog.set 1 helper }

#eval expectEq "a helper reads the passed state"
  (premisesHold readPassedState, rowEntryInput readPassedState 0, stateSourceChecks readPassedState,
    (checkRun readPassedState).findings, (checkRun readPassedState).exit)
  (true, true, some (true, true, true, true), [], some 0)

/-- Isolate the inputs of the state check at the reached begin, the
frames below taken to hold no state but in the last case. A parameter that
names the state refuses the begin whether or not the row reaches it, and with
no parameter and no holder the begin is allowed. Three cases read a location
rooted at the function's own statement. The check does not judge the location:
its binding `w` names nothing here, so the read reaches no state, and a
binding that names the parameter's state is refused by itself
(`OwnershipHeldFit.lean`). -/
private def stateSourceInputs : Option (List Bool) := do
  let l := shadowStateType false
  let (m, f, _) ← stepAt l (1, 0)
  let (c, a, node) ← nodeAt? cells l.prog l.pr 1 0
  let noRow := { c with body := { c.body with row := [] } }
  let noParams := { c with body := { c.body with params := [], row := [] } }
  let noHolders := { a with holders := [] }
  let localRead := nd [.read ⟨.state "w", []⟩] [1]
  let check := fun (ctx : Ctx T) => atomicSources ctx m.store m.store f.act
  return [check noParams a node true, check c noHolders node true, check noRow noHolders node true,
    check noParams noHolders node true, check c a localRead true, check noRow a localRead true,
    check noParams a localRead true, check noParams noHolders node false]

#guard stateSourceInputs == some [false, false, false, true, true, true, true, false]


/-! ## A release that consumes what a frame reads (#1631)

`ConsumeKeeps.refValid_extend` keeps a reference valid across the events of
a release only where the places it selects lie outside the root the release
consumes, and `ConsumeKeeps.ownersLive_release` keeps the release work of a
dead binding owed only while a release under its root is still owed. Each
instance below drops one of those hypotheses and the conclusion fails; with
the hypothesis the conclusion holds. -/

private def consumedHolder : Root := .binding ([], 0) "r"
private def consumedTarget : Place := ⟨.binding ([], 0) "x", []⟩
private def consumedElsewhere : Place := ⟨.binding ([], 0) "y", []⟩

/-- A reference to `consumedTarget` is bound, then `consumed` is consumed. -/
private def bindThenConsume (consumed : Place) : History :=
  #[{ strand := [], kind := .refBind consumedHolder [consumedTarget] ⟨none, []⟩, origin := [] },
    { strand := [], kind := .access { kind := .consume, place := consumed }, origin := [] }]

#guard refValid (bindThenConsume consumedTarget) consumedHolder == false
#guard refValid (bindThenConsume consumedElsewhere) consumedHolder == true

private def consumedKeys : Place := ⟨.binding ([], 0) "ks", []⟩

/-- The same reference, selected through the key set `consumedKeys`: the
release of the set ends it, so `refValid_extend` also asks the key sets a
reference depends on to lie outside the consumed root [PRE-1]. -/
private def bindSelectedThenConsume (consumed : Place) : History :=
  #[{ strand := [], kind := .refBind consumedHolder [consumedTarget] ⟨none, [consumedKeys]⟩, origin := [] },
    { strand := [], kind := .access { kind := .consume, place := consumed }, origin := [] }]

#guard refValid (bindSelectedThenConsume consumedKeys) consumedHolder == false
#guard refValid (bindSelectedThenConsume consumedElsewhere) consumedHolder == true

/-- A dead binding of activation `([], 0)` that still holds a handle: a value
whose release does work. -/
private def deadHandle : Store :=
  (({} : Store).beginActivation ([], 0)).setRoot (.binding ([], 0) "x")
    (some (.owned (.handle ([], 0))))

-- Another release under the binding's root is owed: the binding's release
-- work is owed.
#guard ownersLive deadHandle ({} : Body Nat) ([], 0) [] [⟨.binding ([], 0) "x", [1]⟩] ({} : AState Nat) == true
-- The release of a part leaves no other owed, though the root still holds
-- the rest: the work is owed to no one.
#guard ownersLive deadHandle ({} : Body Nat) ([], 0) [] [] ({} : AState Nat) == false

/-! ### A consumed root that holds a reference (#1631)

`ConsumeKeeps.NoRef` is the hypothesis of the walk lemma: a location is
walked from its root, and a root that holds a reference sends the walk to
the reference's target. Where the consumed root held a reference, the walk
that went through it ends at the root itself afterwards, so a place the
location selected before is no longer selected. The store-level instance
below drops `NoRef`; it does not say a reachable run holds a reference in a
root with release work. -/

private def refRoot : Root := .binding ([], 0) "x"
private def refTarget : Place := ⟨.binding ([], 0) "y", []⟩

private def holdsRef : Store :=
  (({} : Store).beginActivation ([], 0)).setRoot refRoot (some (.ref refTarget))

private def throughRoot : Loc T := .path { root := .binding "x", steps := [.deref] }

#guard concretizesB OwnFixture.cells (fun _ => 0) holdsRef ([], 0) throughRoot refTarget == true
#guard concretizesB OwnFixture.cells (fun _ => 0) (holdsRef.setRoot refRoot none) ([], 0) throughRoot
  refTarget == false


-- A new group of instances goes in a new file under `Fixtures/`, not here.
end OwnCounter
