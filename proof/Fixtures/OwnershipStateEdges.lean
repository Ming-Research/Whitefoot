import Fixtures.OwnershipCounterexamples
import Whitefoot.WalkRealizes

/-!
# Boundary cases of the shared state checks

Lowered graphs whose expected results follow from the draft
specification's OP-12, SHARE-2, SHARE-3, EXEC-2 and WIN-1, independently of
the compiler. The inputs that supply a store after a row keep the machine,
the row's records and its control fixed and change only the object's state;
they are not claimed to be reachable.
-/

namespace OwnCounter.SharedStateEdges

open Kernel OwnFixture

/-- An identity callee for an update of a place of type `t`. -/
private def identity (t : T) : Body T :=
  { params := [("old", t, .own)], result := some t,
    nodes := [nd [.ret (some (.leaf (mv (B "old")))) none] []] }

/-- One statement over an object of state type `ty` whose block is one
update of the place `p`, followed by the handback. Node 2 is the update
and node 3 the end of the statement. -/
private def updateIn (handle ty : T) (init : Owned) (p : RPlace T) (callee : Body T) : Lowered :=
  { prog := [
    { locals := [("h", handle, .own), ("v", ty, .ref)]
      nodes := [
        nd [.share "h" (.leaf (lit init)) ty] [1],
        nd [.atomicBegin "v" (B "h") []] [2],
        nd [.update p 1 [] []] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h"]]] [6],
        nd [retStatus 0] []] },
    callee] }

/-- A struct of two parts, each present or vacant. -/
private def two (a b : Option Owned) : Owned := .agg false 0 (Parts.ofList [a, b])

/-- At node `j`, the realization of the step with the object's state in
the store the row leaves replaced by each of `vs`. The guard checks the
pending destination, if any, the actual store and the binding. -/
private def suppliedStates (l : Lowered) (j : Nat) (dest : Option (List Nat)) (vacated : Option (List Nat))
    (vs : List Owned) : Option (List Bool) := do
  let (m, f, .ok s es ctl) ← OwnCounter.stepAt l (0, j) | none
  let (st, _) ← rootFrame m
  let [o] := st.holding | none
  let q : Place := ⟨.state o, []⟩
  let atNode ← nodeAt? cells l.prog l.pr 0 j
  guard (m.store.root? (.binding f.act "v") == some (.ref q) &&
    ctl.pendingDest == (dest.map (q.below ·)).toList &&
    (vacated.all fun p => !s.holds (q.below p)))
  return vs.map fun v =>
    rowPassesAt (some atNode) (nodeAt? cells l.prog l.pr) Sym.own l.prog { node := some } 0 m.store f.act
      (rowStoreBefore l m st f) st.frames (.ok (s.setRoot q.root (some (.owned v))) es ctl)

/-! ## A consuming update two fields below the state

`Deep` holds an `Outer` and a word, and `Outer` an `Inner` and a word. The
update consumes the `Inner` at path `[0, 0]`. By OP-12 only that place awaits
the callee's result at the row's end; every other part of the state, its
sibling at `[0, 1]`, its parent's sibling at `[1]` and the parent itself,
keeps a value of its type. By SHARE-3 the end hands back a complete state. -/

private def deepUpdate : Lowered :=
  updateIn "Shared<Deep>" "Deep" (strct [strct [strct [u 1], u 2], u 3])
    (via "v" [.field 0, .field 0]) (identity "Inner")

#eval expectEq "deep update, program and run"
  (let r := checkRun deepUpdate
   (premisesHold deepUpdate, r.exit, r.findings)) (true, some 0, [])

/-- The candidate states: only the pending `Inner` vacant; its sibling also
vacant; its sibling of the wrong shape; the whole `Outer` vacant; the outer
word vacant; everything restored; the pending place of the wrong shape. -/
private def deepStates : List Owned :=
  let inner := some (strct [u 1])
  let w2 := some (u 2)
  let w3 := some (u 3)
  [two (some (two none w2)) w3, two (some (two none none)) w3,
   two (some (two none (some (strct [])))) w3, two none w3,
   two (some (two none w2)) none, two (some (two inner w2)) w3,
   two (some (two (some (strct [])) w2)) w3]

#eval expectEq "deep update, only the pending place is exempt at the row's end"
  (suppliedStates deepUpdate 2 (some [0, 0]) (some [0, 0]) deepStates)
  (some [true, false, false, false, false, true, true])

#eval expectEq "deep update, the end hands back a complete state"
  (suppliedStates deepUpdate 3 none none deepStates)
  (some [false, false, false, false, false, true, false])

/-! ## An update that reads its target

The word at `Outer`'s field 1 is copied into the callee, so by OP-12 the
target still holds its old value until the commit: no part of the state
awaits a value at the row's end, though the control names the target as
its destination. -/

private def copyUpdate : Lowered :=
  updateIn "Shared<Outer>" "Outer" (strct [strct [u 1], u 2]) (via "v" [.field 1]) (identity "u64")

#eval expectEq "copied target, the state stays whole at the row's end"
  (suppliedStates copyUpdate 2 (some [1]) none
    [two (some (strct [u 1])) none, two none (some (u 2)), two (some (strct [u 1])) (some (strct [])),
     two (some (strct [u 1])) (some (u 2))])
  (some [false, false, false, true])

#eval expectEq "copied target, the row leaves the word in place"
  (show Option Bool from do
    let (m, _, .ok s _ _) ← OwnCounter.stepAt copyUpdate (0, 2) | none
    let (st, _) ← rootFrame m
    let [o] := st.holding | none
    return s.holds ((⟨.state o, []⟩ : Place).below [1])) (some true)

/-! ## A consuming update of a filled window slot

The state is a window of two filled slots. Only the slot the update
consumes awaits its result at the row's end; the other filled slot keeps
its value [WIN-1, OP-12]. -/

private def slotUpdate : Lowered :=
  updateIn "Shared<Slots<Box<u64>>>" "Slots<Box<u64>>"
    (storage 2 2 0 [some (strct [u 1]), some (strct [u 2])])
    (via "v" [.index "Slots<Box<u64>>" 0]) (identity "Box<u64>")

private def slotStates : List Owned :=
  let b := some (strct [u 5])
  [storage 2 2 0 [none, b], storage 2 2 0 [b, none], storage 2 2 0 [none, none],
   storage 2 2 0 [b, b], storage 2 2 0 [none, some (u 5)]]

#eval expectEq "slot update, only the consumed slot is exempt at the row's end"
  (suppliedStates slotUpdate 2 (some [Layout.slots, 0]) (some [Layout.slots, 0]) slotStates)
  (some [true, false, false, true, false])

#eval expectEq "slot update, the end hands back every filled slot"
  (suppliedStates slotUpdate 3 none none slotStates)
  (some [false, false, false, true, false])

/-! ## A handle that another strand created

The parent creates a word and starts a strand that receives the handle by
value. The child's parameter and binder declare either the word's type or
`u8`. By SHARE-2 and EXEC-2 the binder is a reference to the state of the
object, whose type is fixed at its creation; the `u8` declarations disagree
with it, and the `u64` the state holds is no value of the binder's type while
the statement waits or is open. The run checks the child's begin at each
machine where it is next to run, so each finding is counted once. -/

private def startedHandle (bad : Bool) : Lowered :=
  let handle := if bad then "Shared<u8>" else "Shared"
  let ty := if bad then "u8" else "u64"
  { prog := [
    { locals := [("h", "Shared", .own), ("pending", "unit", .own)],
      nodes := [
        nd [.share "h" (.leaf (lit (u 7))) "u64"] [1],
        nd [.start 1 [mv (B "h")] (some "pending")] [2],
        nd [.joinOne "pending"] [3],
        nd [.scopeExit [["h", "pending"]]] [4],
        nd [retStatus 0] []] },
    { params := [("h", handle, .own)], locals := [("w", ty, .ref)], result := some "unit",
      nodes := [
        nd [.atomicBegin "w" (B "h") []] [1],
        nd [.atomicEnd "w"] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [.scopeExit [["h"]]] [4],
        nd [retUnit] []] }] }

#eval expectEq "creation type across strands"
  ([false, true].map fun bad =>
    let L := startedHandle bad
    let r := checkRun L
    (premisesHold L, r.exit, (r.of "realizes").eraseDups))
  [(true, some 0, []), (true, some 0, ["function 1 node 0: creation type",
    "function 1 node 0: guard state", "function 1 node 1: open state"])]

/-! ## Two objects of different types

Each begin is compared with its own object's creation, not with every
creation of the program. -/

private def twoObjects : Lowered :=
  { prog := [
    { locals := [("a", "Shared", .own), ("b", "Shared<Outer>", .own), ("x", "u64", .ref),
        ("y", "Outer", .ref)],
      nodes := [
        nd [.share "a" (.leaf (lit (u 1))) "u64"] [1],
        nd [.share "b" (.leaf (lit (strct [strct [u 1], u 2]))) "Outer"] [2],
        nd [.atomicBegin "x" (B "a") []] [3],
        nd [.atomicEnd "x"] [4],
        nd [.scopeExit [["x"]]] [5],
        nd [.atomicBegin "y" (B "b") []] [6],
        nd [.atomicEnd "y"] [7],
        nd [.scopeExit [["y"]]] [8],
        nd [.scopeExit [["a", "b"]]] [9],
        nd [retStatus 0] []] }] }

#eval expectEq "two objects, program and run"
  (let r := checkRun twoObjects
   (premisesHold twoObjects, r.exit, r.findings)) (true, some 0, [])

end OwnCounter.SharedStateEdges
