import Whitefoot.DescribeProof.Returns.Supplied
import Fixtures.CalleeNames
import Fixtures.SuppliedCallEnds

/-! # Captures across a linked return -/

namespace SuppliedReturnBoundary

open Kernel Kernel.Prelude Fixture CallForms SuppliedCallStates

private def appendBoundary : Option (Bool × Bool × Bool × Bool) := do
  let p := placing 1
  let l ← p.linked
  let lay := CalleeNames.layoutOf l
  let entry ← lay.entry "place_back#1"
  let ms := p.run l
  let (s, caller, passed) ← ms.findSome? fun m => (readyOf m).findSome? fun (s, g) =>
    match rowOf l m s g with
    | some (.ok _ _ (.call pt args _ _)) =>
      if pointOf pt == entry then some (s, g.act, args) else none
    | _ => none
  let h ← passed.lookup "window"
  let q := Place.binding caller (binderName "w" [0])
  let slot := q.below (Layout.slotPath 0)
  let len := q.below [Layout.len]
  let (m, f, out, es) ← ms.findSome? fun m => do
    let st ← m.strand? s
    let [f, g] := st.frames | none
    guard (g.act == caller && f.point == entry)
    let some (.ok out es (.ret [.unit])) := rowOf l m s f | none
    some (m, f, out, es)
  let saved := Root.binding f.act (entryName "window")
  let final := m.afterRow s out es
  guard (passed.lookup (entryName "window") == some h && h.targets == some [q])
  guard (m.store.root? (.binding f.act "window") == some h && m.store.root? saved == some h &&
    out.root? saved == some h && refValid m.trace (.binding f.act "window"))
  guard (m.store.get? len == some (.owned (.int 64 false 0)) &&
    out.get? len == some (.owned (.int 64 false 1)) && out.get? slot == some (.owned (codeV 7)))
  let writes := ((RowEvent.accesses es).filter (·.writes)).map (·.place)
  let matchesTarget := fun (x : Place) => writes == [x.below (Layout.slotPath 0), x.below [Layout.len]]
  let without := final.trace.filter fun e => match e.kind with
    | .refBind r _ _ => r != saved
    | _ => true
  return (matchesTarget q, matchesTarget (Place.binding f.act (binderName "w" [0])),
    refValid final.trace saved && !refValid without saved, (lay.site entry).isNone && lay.supplied entry == some "place_back#1")

#guard appendBoundary.map (fun b => (b.1, b.2.1, b.2.2.1)) == some (true, false, true)
#guard appendBoundary.map (fun b => b.2.2.2) == some true

private def joined : Option Bool := do
  let p ← forms.find? (·.what == "a started close")
  let l ← p.linked
  let call ← (SuppliedCallEnds.endsOf p l)[1]?
  let [last] := call.ends | none
  let result := (Held.owned (codeV 5)).received
  return call.kind == "joined" && last.strands.any fun st =>
    match st.frames, st.resultTo with
    | [f], some dest =>
      (CalleeNames.layoutOf l).supplied f.point == some "shared_close#1" && f.dests.isEmpty &&
        (p.run l).any fun m => (m.strand? st.id).any fun child =>
          child.completed && child.result == some result && call.moment.store.get? dest == some result
    | _, _ => false

#guard joined == some true

end SuppliedReturnBoundary
