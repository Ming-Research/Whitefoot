import Whitefoot.DescribeProof.Returns.Supplied
import Fixtures.CalleeNames
import Fixtures.SuppliedCallEnds

/-! # Captures across a linked return -/

namespace SuppliedReturnBoundary

open Kernel Kernel.Prelude Fixture CallForms SuppliedCallStates

open Kernel.DescribeProof.Returns.Supplied

/-- Lost evidence and a different physical selection both rule out the
conclusion of the trace extension used at a return. -/
private def recordedAt (trace : History) (r : Root) (q : Place) (base : RefSupport) : Bool :=
  refValid trace r && (lastBind trace r).any fun b => b.2.1 == [q] && b.2.2 == base

theorem recorded_after {t : History} {r : Root} {q : Place} {base : RefSupport} {i : Nat}
    (es : List Event) (last : lastBind t r = some (i, [q], base)) (valid : refValid t r = true)
    (safe : ∀ e ∈ es, Preserves r [q] base e) :
    recordedAt (t ++ es.toArray) r q base = true := by
  obtain ⟨bound, live⟩ := Kernel.DescribeProof.Returns.Supplied.extend es t last valid safe
  simp [recordedAt, bound, live]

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
  let other := Place.binding f.act (binderName "w" [0])
  let window ← out.get? q
  let twin := out.setRoot other.root (some window)
  guard (twin.get? q == some window && twin.get? other == some window)
  let matchesTarget := fun (x : Place) => writes == [x.below (Layout.slotPath 0), x.below [Layout.len]]
  guard (recordedAt final.trace saved q h.support && !recordedAt final.trace saved other h.support)
  let without := final.trace.filter fun e => match e.kind with
    | .refBind r _ _ => r != saved
    | _ => true
  return (matchesTarget q, matchesTarget other,
    !recordedAt without saved q h.support && !refValid without saved,
    (lay.site entry).isNone && lay.supplied entry == some "place_back#1")

#guard appendBoundary.map (fun b => (b.1, b.2.1, b.2.2.1)) == some (true, false, true)
#guard appendBoundary.map (fun b => b.2.2.2) == some true

/-- Number the supplied declarations immediately after the source functions.
Only points of linked definitions are in this projection. -/
private def childPoints (l : Linked) : NodeMap SourcePt Ty where
  node _ := none
  supplied p := do
    let q := LinkedPoints.linkedAt p
    guard (LinkedPoints.pointOf q == p)
    let (i, first) ← match q with
      | .source _ => none
      | .enter i => some (i, true)
      | .resume i => some (i, false)
    let d ← l.code.definitions[i]?
    guard (first || d.after.isSome)
    return ⟨l.src.fns.length + i, i, first, none⟩

private def joined : Option Bool := do
  let p ← forms.find? (·.what == "a started close")
  let l ← p.linked
  let call ← (SuppliedCallEnds.endsOf p l)[1]?
  let [last] := call.ends | none
  let result := (Held.owned (codeV 5)).received
  let ms := p.run l
  let (parent, act, entry, args, toPlace, born, childId, resume) ← (ms.zip (ms.drop 1)).findSome? fun (m, born) =>
    (readyOf m).findSome? fun (s, g) =>
      match rowOf l m s g with
      | some (.ok _ _ (.start pt args (some dest) next none)) =>
        let child := g.origin ++ [(m.counts g.origin).started]
        some (s, g.act, pointOf pt, args, dest, born, child, pointOf next)
      | _ => none
  guard (!args.isEmpty)
  let .enter index := LinkedPoints.linkedAt entry | none
  let definition ← l.code.definitions[index]?
  guard (definition.fn.name == "shared_close#1" && definition.entry == .enter index &&
    (childPoints l).entryFunction entry == some (l.src.fns.length + index))
  let after ← born.strand? parent
  let caller ← after.frames.head?
  guard (caller.act == act && caller.point == resume && caller.children.contains childId)
  let identifies := fun (frames : List (Frame SourcePt)) =>
    Strands.lastFn (childPoints l) frames == some (l.src.fns.length + index)
  return call.kind == "joined" && last.strands.any fun st =>
    match st.frames, st.resultTo with
    | [f], some dest =>
      st.id == childId && f.act == (childId, 0) && (childPoints l).entryFunction f.point == none &&
      identifies st.frames && (ms.all fun m =>
        match m.strand? st.id with
        | none => true
        | some child => child.completed || identifies child.frames) &&
      dest == toPlace && (born.strand? st.id).any (fun child =>
        identifies child.frames && child.resultTo == some dest && child.resultRelease.isNone &&
          child.frames.any (fun h => h.point == entry && h.act == f.act && h.origin == childId) &&
          args.all fun (x, a) => born.store.root? (.binding f.act x) == some a) &&
      (ms.any fun m => (readyOf m).any fun (s, g) =>
        s == parent && g.act == act && g.children.contains st.id &&
          match rowOf l m s g with
          | some (.ok _ _ (.joinOne target _)) => target == dest
          | _ => false) &&
      (CalleeNames.layoutOf l).supplied f.point == some "shared_close#1" && f.dests.isEmpty &&
        ms.any fun m => (m.strand? st.id).any fun child =>
          child.completed && child.result == some result && call.moment.store.get? dest == some result
    | _, _ => false

#guard joined == some true

end SuppliedReturnBoundary
