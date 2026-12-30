import Fixtures.SuppliedSites
import Whitefoot.CallProof.WriteSources

/-! # Keep declared writes distinct at the same supplied parameter [PAR-1] -/

namespace WriteSources
open Kernel Kernel.CallProof Kernel.Prelude

private def appendRow : EffRow :=
  [{ cat := .writes, root := "window", steps := [.measure "len"] },
   { cat := .writes, root := "window", steps := [.part .next] }]

private def len : RowRegion := { path := [], selection := .measure "len" }
private def next : RowRegion := { path := [], selection := .window "next" }

example : projectedRow appendRow = some [(true, "window", len), (true, "window", next)] := rfl
example : projectedWrite appendRow 1 "window" next := by decide
example : ¬ projectedWrite appendRow 0 "window" next := by decide
example : ¬ projectedWrite appendRow 1 "value" next := by decide
example : ¬ projectedWrite appendRow 1 "window" len := by decide
example : ¬ projectedWrite [{ cat := .reads, root := "window", steps := [.part .next] }]
    0 "window" next := by decide

example {effects : List (Bool × String × RowRegion)} (h : projectedRow appendRow = some effects) :
    effects[1]? = some (true, "window", next) :=
  projectedWrite_at h (by decide)

-- One build and one execution. Look up the callee from the frame
-- which actually emitted both accesses, before projecting any points.
private def appendStep (l : CallForms.Linked) (code : LinkedCode SourcePt)
    (m post : Machine (CallPoint SourcePt)) (st : Strand (CallPoint SourcePt)) : Option Bool := do
  let f ← st.frames.head?
  let .enter i := f.point | none
  let d ← code.definitions[i]?
  guard (d.fn.name == "place_back#2")
  let app ← d.selected
  guard (app.fn.name == "place_back")
  let decl ← l.src.linked.lookup d.fn.name
  let row := d.fn.boundary.row
  guard (decl.effects == [(true, "window", len), (true, "window", next)] &&
    projectedWrite row 0 "window" len && projectedWrite row 1 "window" next &&
    !projectedWrite row 1 "window" len && !projectedWrite row 1 "value" next)
  let r := Place.binding ([], 0) (binderName "r" [0])
  guard (m.store.root? (.binding f.act (entryName "window")) == some (Held.ref r))
  let .ok _ evs _ := execRow st.reach (d.first f.act) m.store [] | none
  let accesses := RowEvent.accesses evs
  let writes := accesses.zipIdx.filter fun (a, _) => a.kind == .write && a.place.root == r.root
  let [(a, h), (b, k)] := writes | none
  guard (h < k && (stepAccesses m post)[h]? == some (st.id, a) &&
    (stepAccesses m post)[k]? == some (st.id, b))
  let length := r.below [Layout.len]
  let slot := r.below (Layout.slotPath 0)
  let beforeA ← rowStoreBefore code m st f h
  let beforeB ← rowStoreBefore code m st f k
  guard (beforeA.get? a.place == m.store.get? a.place && beforeB.get? b.place == m.store.get? b.place)
  guard ((a.place == length && b.place == slot) || (b.place == length && a.place == slot))
  let main ← l.src.fn? "main"
  let ctx := MemberCtx.of l.prm l.src main [] (.statement [2] [2])
  let [u, v] := ctx.view.accesses.filter (·.use.writes) | none
  let p ← u.place
  let q ← v.place
  return p.place == ⟨.binding (binderName "r" [0]), [.measure Layout.len]⟩ &&
    q.place == ⟨.binding (binderName "r" [0]), [.part "Ring" .next]⟩ &&
    !u.own && !v.own && !u.defines && !v.defines &&
    post.store.get? slot == some (.owned (CallForms.codeV 2))

private def findAppend (l : CallForms.Linked) (code : LinkedCode SourcePt) (env : Env) :
    Nat → Machine (CallPoint SourcePt) → Option Bool
  | 0, _ => none
  | fuel + 1, m => do
    let post ← (nextMachines code env m).head?
    match m.strands.findSome? (appendStep l code m post) with
    | some result => return result
    | none => findAppend l code env fuel post

private def linkedAppend : Option Bool := do
  let env := { CallForms.answering [(([], 0), Fixture.statusV 0)] with overlap := fun _ _ => true }
  let l ← CallForms.link SuppliedSites.ringProgram.1 SuppliedSites.ringProgram.2 [] env
  let code := l.code.withSites l.src l.prm
  findAppend l code env 200 (Machine.start code)

#guard linkedAppend == some true

end WriteSources
