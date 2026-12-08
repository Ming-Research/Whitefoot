import Fixtures.OwnershipCases

/-!
# Instances the statements of part L4 did not hold of as first written

Each section builds an accepted program and code that departs from the
lowering of `Lowering.lean` at one point (`Lowered.patch`), or a store the
lowering reaches, in which every hypothesis of one statement of
`Whitefoot/OwnStatements.lean`, as part L4 first wrote it, held at one step
and its conclusion did not. The `#guard`s check the decidable hypotheses: the
program is accepted, formed and keeps its consumed arguments apart, and every
step of the run up to the instance realizes its node (`stepRealizes`, no
finding `realizes`); a comment gives each remaining hypothesis and why it
holds. `research/investigations/spec-redesign/LEAN-L4.md` names each
correction.

The valuation of a run is the one `checkRun` keeps: a captured symbol's value
the step that read it gave, a literal its own number.
-/

namespace OwnCounter

open Kernel OwnFixture

/-- The conjuncts of `RealizesProgram` that judge the program alone. -/
def premisesHold (L : Lowered) : Bool :=
  accepted cells L.pr L.prog && programFormed cells L.pr L.prog && programArgsApart cells L.pr L.prog

/-- Whether every step a run took, up to its end, realized its node. -/
def realizedThroughout (r : Report) : Bool := (r.of "realizes").isEmpty

/-- The root strand and its running frame. -/
def rootFrame (m : Machine Pt) : Option (Strand Pt × Frame Pt) :=
  match m.strands with
  | st :: _ =>
    match st.frames with
    | f :: _ => some (st, f)
    | [] => none
  | [] => none

/-- The machine at the first step at point `pt`, and what that step gives. -/
def stepAt (L : Lowered) (pt : Pt) : Option (Machine Pt × Frame Pt × RowResult Pt) :=
  let m := (checkRunUntil L (· == pt)).machine
  match rootFrame m with
  | some (st, f) => if f.point == pt then some (m, f, execRow st.reach (L.rowAt pt f.act) m.store []) else none
  | none => none

/-- Whether the execution ended with a status that is a reference. -/
def endsWithRef (L : Lowered) : Bool :=
  match (checkRun L).machine.ended with
  | some (.ref _) => true
  | _ => false

/-! ## A reference to a place its formation did not select

`ValidReferenceExists`, `StaticValidityIsRefValid` and
`ResolveAgreesWithConcretize`. The formation `r = &x` writes a reference to
`y.5`, a part `y` does not have. The step makes the formation's one access, the
write of `r`, so it realizes its node. At the next node `r` is valid by the
static judgment and selects no existing place, and its run-time resolution
`y.5` is no place its static location `x` selects; after `y` is consumed, `r`
is not valid by the trace while the static judgment still holds it valid. -/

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
      | .binding act _, .ref _ => .ref ⟨.binding act "y", [5]⟩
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
#guard realizedThroughout (checkRun wrongRef)
#guard !((checkRun wrongRef).of "ValidReferenceExists").isEmpty
#guard !((checkRun wrongRef).of "StaticValidityIsRefValid").isEmpty
#guard resolvesOutside wrongRef (0, 3) (via "r")

/-! ## A range reference with fewer elements than `hi - lo`

`RangeLenIsDifference`. The formation `view = &values[0..2]` writes a range
of one element; its accesses are the formation's. -/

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
      | .range b es => .range b (es.take 1)
      | v => v) id)] }

/-- The number of elements the range reference `r` holds after the step at
`pt`. -/
def rangeLenAfter (L : Lowered) (pt : Pt) (r : String) : Option Nat :=
  match stepAt L pt with
  | some (_, f, .ok store _ _) =>
    match store.root? (.binding f.act r) with
    | some (.range _ es) => some es.length
    | _ => none
  | _ => none

#guard premisesHold shortRange
#guard realizedThroughout (checkRun shortRange)
#guard rangeLenAfter shortRange (0, 1) "view" == some 1

/-! ## A reference that leaves its function

`NoReferenceInValues`. The callee's assignment through its reference
parameter writes, in place of the value, a reference to the callee's own
parameter into the caller's binding `x`; the caller copies `x` into `y` and
returns `y`. The callee's step makes the assignment's accesses at the places
its locations select, and the return's value is not judged, so every step
realizes its node, and the execution ends with a reference. -/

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
    { params := [("r", "u64", .ref)],
      nodes := [
        nd [.assign (via "r") (.leaf (lit (u 7))), .scopeExit []] [1],
        nd [retUnit] []] }],
    patch := [((1, 0), patchRow (fun p v =>
      if p == Place.binding ([], 0) "x" then .ref (Place.binding ([], 1) "r") else v) id)] }

#guard premisesHold escapeThroughParam
#guard realizedThroughout (checkRun escapeThroughParam)
#guard endsWithRef escapeThroughParam

/-- `main` returns, in place of its status, a reference to its binding `x`. -/
def returnsRef : Lowered :=
  { prog := [{
      locals := [("x", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (u 1)))] [1],
        nd [retStatus 0] []] }],
    patch := [((0, 1), patchRow (fun _ v => v) fun c =>
      match c with
      | .ret _ => .ret (some (.ref (Place.binding ([], 0) "x")))
      | c => c)] }

#guard premisesHold returnsRef
#guard realizedThroughout (checkRun returnsRef)
#guard endsWithRef returnsRef

/-! ## An entry that takes a parameter

`ConsumedNotReused`. The machine starts the entry with no binding
(`Machine.start`), so the entry's own parameter, live by the judgment on
entry, holds no value; the read of it is not defined, which every step
realizes. -/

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

/-! ## Owned values of another shape than their type's

`ValidReferenceExists`: the initialization of the struct `x` writes `()`, so
`r = &x.0`, which writes the reference its formation selects, names no
existing place. `ReleaseFixedPerEdge`: the initialization of `o: Outer`
writes a struct of one part, so the move out of `o.0` leaves `o` with no part
`1`, which the step's scope exit then releases. `NoHoleObserved`: the
initialization of a window writes a slot below its `len` holding no value, or
a `len` past its capacity, which [WIN-1]'s shape as `windowShaped` reads it
admits. Every write is at the place its node writes. -/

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
#guard realizedThroughout (checkRun unitStruct)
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
#guard realizedThroughout (checkRunUntil missingField (· == (0, 2)))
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
#guard realizedThroughout (checkRun (windowRead holeBelowLen 1))
#guard !((checkRun (windowRead holeBelowLen 1)).of "NoHoleObserved").isEmpty
#guard windowShaped cells "Slots<u64>" lenPastCap
#guard premisesHold (windowRead lenPastCap 3)
#guard realizedThroughout (checkRun (windowRead lenPastCap 3))
#guard !((checkRun (windowRead lenPastCap 3)).of "NoHoleObserved").isEmpty

/-! ## Two subscripts of a ring proved apart that select one slot

`OverlapSound`. The judgment separates `w[i]` from `w[k]`, and `w[a..b]`
from `w[c..d]`, by facts that hold in the store; the ring's slot map is
`(head + i) mod cap`, so offsets `0` and `cap` select one slot. The statement
quantifies over every pair of resolved places, so no step needs to access
them; the run reaches the frame with every step realized, under any
valuation, since no node's location captures a symbol. The last instance
proves both offsets below `len`, which is past the capacity. -/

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
  if s == 100 then 0 else if s == 101 then 1 else if s == 102 then 2 else if s == 103 then 3 else s

/-- Whether, at the frame at node 2, the judgment says `p` and `q` are
disjoint, every fact the derivation states holds, and some machine place `p`
selects overlaps one `q` selects. -/
def overlapAtFrame (L : Lowered) (p q : RPlace T) : Bool :=
  match stepAt L (0, 2) with
  | some (m, f, _) =>
    judge cells (L.pr 0 2) p q == .disjoint &&
      L.facts.all (fun (_, x) => x.holds cells ringVal m.store f.act) &&
      (selPlaces cells ringVal m.store f.act p).any fun a =>
        (selPlaces cells ringVal m.store f.act q).any fun b => a.overlaps b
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
#guard premisesHold (ringFrame lenPastCap [.ne 100 102, .ltLen 100 (B "w"), .ltLen 102 (B "w")])
#guard overlapAtFrame (ringFrame lenPastCap [.ne 100 102, .ltLen 100 (B "w"), .ltLen 102 (B "w")])
  (ringAt 100) (ringAt 102)

/-! ## A creation's walk that is the derived walk at one value only

`ReleaseWalkOrder`, its first conjunct. The creation of the shared object
holding the ring carries a walk equal to the derived walk of `Ring<Shared>`
at the value it creates, and empty at every value whose `len` is not 2, so
the creation realizes its node. A value of the same shape with `len` 1 holds
handles the derived walk of every type ends or none of them; the walk the
machine keeps ends none of them while the derived walk of the object's type
ends one, and a derived walk visits by the value's shape, so no type's
derived walk is the kept one. -/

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

end OwnCounter
