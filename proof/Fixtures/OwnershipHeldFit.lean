import Fixtures.OwnershipCounterexamples
import Fixtures.OwnershipAtomicRealizesWalk
import Fixtures.OwnershipAtomicTesting

/-! # A parameter and a second atomic binding of the same state

At function 1 node 0 the row has written its binding. Applying its control
would stop the strand. `RowHeldFit` speaks of the result of the row itself.
The two declarations of the handle agree when `asWindow` is false. -/

namespace OwnCounter

open Kernel OwnFixture

/-- The caller passes a reference to a field at the offsets of slot zero,
and the handle by value. The record always has that field. In the window
view the length must count it filled. -/
def stateOverField (n : Nat) (asWindow : Bool) : Lowered :=
  let ty := if asWindow then "Slots<u64>" else "WindowRecord"
  let handle := if asWindow then "Shared<Slots<u64>>" else "Shared<WindowRecord>"
  { prog := [
    { locals := [("h", "Shared<WindowRecord>", .own), ("v", "WindowRecord", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (storage n 1 0 [some (u 7)]))) "WindowRecord"] [1],
        nd [.atomicBegin "v" (B "h") []] [2],
        nd [.call 1 [.ref (via "v" [.field Layout.slots, .field 0]), .own (mv (B "h"))] [] none false] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h"]]] [6],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref), ("h", handle, .own)], row := [rowReads "p"],
      locals := [("w", ty, .ref)],
      nodes := [
        nd [.atomicBegin "w" (B "h") []] [1],
        nd [.read (via "p")] [2],
        nd [.atomicEnd "w"] [3],
        nd [.scopeExit [["w"]]] [4],
        nd [.scopeExit [["h"]]] [5],
        nd [retUnit] []] }] }

private def casesAtBegin : List Lowered :=
  [stateOverField 0 true, stateOverField 1 true, stateOverField 0 false]

-- The decidable data of `realizes_of_walk`. The lowering uses the unpatched
-- creation walk, the default entry, no cached analysis and no positive answers.
#eval expectEq "state over field, program and constants" (casesAtBegin.map fun L =>
    (staticPremises cells L.pr L.prog, premisesMissed L, noReboundHolders cells L.pr L.prog,
      L.insAgree, rootFaults cells L))
  (List.replicate 3 (true, [], true, true, []))
#eval expectEq "state over field, realization at every reached machine" (casesAtBegin.map fun L =>
    (walk L ({} : Env).unordered (realizedTest L) (fun _ _ => ()) (fun _ _ => true) 8 () (Machine.start L),
      (checkRun L).of "realizes"))
  (List.replicate 3 (true, []))

/-- There is just one hole, the parameter's entry target. Check the input
target map and the other row obligations beside `finalFit`. -/
private def atSecondBegin (L : Lowered) :
    Option (Option T × Bool × Bool × List Finding × Option (Bool × Bool × Bool)) := do
  let (m, f, .ok s _ (.atomicBegin o _ _)) ← stepAt L (1, 0) | none
  let (st, _) ← rootFrame m
  let (c, a, _) ← nodeAt? cells L.prog L.pr 1 0
  let q : Place := ⟨.state o, []⟩
  guard (st.holding == [o] && m.ended.isNone && st.pending.isEmpty &&
    frameTypes L st.frames m.store q.root == some "WindowRecord" &&
    (match st.mode with | .run => true | _ => false) &&
    (match stepStrand L {} m st.id with
     | .stop (.stuck why) => why == "an atomic statement inside another"
     | _ => false))
  return (frameTypes L st.frames s q.root,
    targetsShared cells Sym.own m.store (frameTypes L st.frames m.store) c.body f.act (fun _ => none) a,
    rowHoles m.store c.body f.act [] == [q.below [Layout.slots, 0]] &&
      entriesTyped cells s (frameTypes L st.frames s) c.body f.act,
    rowFindings cells L [] m st f, finalFit L L.pr 1 0 "w" q)

#eval expectEq "state over field, selection and fit" (casesAtBegin.map atSecondBegin)
  [some (some "Slots<u64>", true, true, [], some (false, true, false)),
   some (some "Slots<u64>", true, true, [], some (false, true, true)),
   some (some "WindowRecord", true, true, [], some (false, true, true))]
#eval expectEq "state over field, agreement after the row"
  (casesAtBegin.map fun L => (checkRun L).of "RowEventsAgree") [["function 1 node 0"], [], []]

/-- As in `windowOverSlot`, only the slot parameter is reached. The
window is the caller's object state and the callee writes the slot
through the reference parameter, without opening another statement. -/
def stateOverSlot : Lowered :=
  let slot := via "v" [.index "Slots<u64>" 1]
  { prog := [
    { locals := [("h", "Shared<Slots<u64>>", .own), ("v", "Slots<u64>", .ref)],
      nodes := [
        nd [.share "h" (.leaf (lit (full [u 1, u 2]))) "Slots<u64>"] [1],
        nd [.atomicBegin "v" (B "h") []] [2],
        nd [.call 1 [.ref (via "v"), .ref slot] [slot] none false] [3],
        nd [.atomicEnd "v"] [4],
        nd [.scopeExit [["v"]]] [5],
        nd [.scopeExit [["h"]]] [6],
        nd [retStatus 0] []] },
    (windowOverSlot true).prog.getD 1 {}] }

#eval expectEq "state over slot, program and run"
  (let r := checkRun stateOverSlot
   (premisesHold stateOverSlot, r.exit, r.findings)) (true, some 0, [])
#eval expectEq "state over slot, selected window and changed element"
  (show Option (Bool × Bool × Option (Bool × Bool × Bool)) from do
    let (m, _, .ok s _ _) ← stepAt stateOverSlot (1, 0) | none
    let (st, _) ← rootFrame m
    let [o] := st.holding | none
    let q : Place := ⟨.state o, []⟩
    let slot := q.below [Layout.slots, 1]
    return (holesAt stateOverSlot (1, 0) == some [slot],
      m.store.get? slot == some (.owned (u 2)) && s.get? slot == some (.owned (u 9)),
      finalFit stateOverSlot stateOverSlot.pr 1 0 "r" q))
  (some (true, true, some (false, true, true)))

/-- A state supplied by a reached parameter cannot also come from a
statement binding of this same activation. Check the base even when the
range selects no elements. -/
private def separate (b : Body T) (act : ActId) (entry now : Store) : Bool :=
  let away := fun (q : Place) =>
    match q.root with
    | .state o => b.atomicBinders.all fun x => now.root? (.binding act x) != some (.ref ⟨.state o, []⟩)
    | _ => true
  b.params.all fun (x, _, mode) =>
    mode != .ref || !b.inRow x ||
      match entry.root? (.binding act (entryName x)) with
      | some v => v.base.all away && (v.targets.getD []).all away
      | none => true

private def alternatives (L : Lowered) (m : Machine Pt) (st : Strand Pt) (f : Frame Pt) :
    Bool × Bool × Bool :=
  match L.prog[f.point.1]?, execRow st.reach (L.rowAt f.point f.act) m.store [] with
  | some b, .ok s _ ctl =>
    let first := match ctl with
      | .atomicBegin .. => st.reach.holding.isEmpty
      | _ => true
    (first, separate b f.act m.store m.store, separate b f.act m.store s)
  | _, _ => (true, true, true)

#eval expectEq "second begin, empty holding and separation before and after"
  (casesAtBegin.map fun L => show Option (Bool × Bool × Bool) from do
    let (m, f, _) ← stepAt L (1, 0)
    let (st, _) ← rootFrame m
    pure (alternatives L m st f))
  (List.replicate 3 (some (false, true, false)))

private def permits (L : Lowered) (m : Machine Pt) : Bool :=
  m.ended.isSome || m.strands.all fun st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ => alternatives L m st f == (true, true, true)
    | _, _, _ => true

#eval expectEq "state origins, ordinary calls and repeated statements"
  ([calleeWritesState, statementThroughRefParam, statementInLoop, stateOverSlot,
    windowOverSlot true, windowOverSlot false].map fun L =>
      walk L ({} : Env).unordered (permits L) (fun _ _ => ()) (fun _ _ => true) 48 () (Machine.start L))
  (List.replicate 6 true)

/-- No incoming state and just one begin. The caller passes a handle
to a word. Only the callee's declarations change. -/
private def handleAtCall (asWindow : Bool) : Lowered :=
  let ty := if asWindow then "Slots<u64>" else "u64"
  let handle := if asWindow then "Shared<Slots<u64>>" else "Shared"
  { prog := [
    { locals := [("h", "Shared", .own)],
      nodes := [
        nd [.share "h" (.leaf (lit (u 7))) "u64"] [1],
        nd [.call 1 [.own (mv (B "h"))] [] none false] [2],
        nd [.scopeExit [["h"]]] [3],
        nd [retStatus 0] []] },
    { params := [("h", handle, .own)], locals := [("w", ty, .ref)],
      nodes := [
        nd [.atomicBegin "w" (B "h") []] [1],
        nd [.atomicEnd "w"] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [.scopeExit [["h"]]] [4],
        nd [retUnit] []] }] }

private def firstBegin (L : Lowered) : Option (Bool × Bool × List Finding) := do
  let (m, f, .ok _ _ (.atomicBegin ..)) ← stepAt L (1, 0) | none
  let (st, _) ← rootFrame m
  let (c, a, _) ← nodeAt? cells L.prog L.pr 1 0
  let rt := frameTypes L st.frames m.store
  return (frameAgrees cells Sym.own m.store m.trace rt c.body f.act [] [] a,
    targetsShared cells Sym.own m.store rt c.body f.act (fun _ => none) a,
    rowFindings cells L [] m st f)

#eval expectEq "state of an owned handle, premises and exit" ([true, false].map fun w =>
    let L := handleAtCall w
    (staticPremises cells L.pr L.prog, premisesHold L, noReboundHolders cells L.pr L.prog,
      walk L ({} : Env).unordered (fun m => realizedTest L m && permits L m)
        (fun _ _ => ()) (fun _ _ => true) 24 () (Machine.start L), (checkRun L).exit))
  (List.replicate 2 (true, true, true, true, some 0))
#eval expectEq "state of an owned handle, first begin" ([true, false].map fun w => firstBegin (handleAtCall w))
  [some (true, true, [("RowLastBinding", "function 1 node 0: w")]), some (true, true, [])]

end OwnCounter
