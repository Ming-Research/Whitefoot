import Fixtures.OverlapStates
import Fixtures.ReadBodyRows
import Whitefoot.ReadBodies.Launches
import Whitefoot.SafetyProof.Ordered

/-! # The store read by an ordered iteration's length question

Specialize #2142's LoopSelection probe to the premise consumed by
MemberTurn.state. This checks a body and state reading, without assuming
that a complete accepted reader has those projections. -/

namespace MemberAnswers

open Kernel Fixture OverlapStatesProbe

/-- At a dereference the selection does not depend on the offset. -/
private theorem length_eq {T : Type} [DecidableEq T] (tc : TypeCells T) (v w : Valuation)
    (s : Store) (a : ActId) (root : SRoot) :
    lenOf tc v s a ⟨root, [.deref]⟩ = lenOf tc w s a ⟨root, [.deref]⟩ := by
  have same : concretize tc v s a ⟨root, [.deref]⟩ = concretize tc w s a ⟨root, [.deref]⟩ := by
    unfold concretize
    cases rootSel s a root with
    | none => rfl
    | some sel => cases sel <;> rfl
  unfold lenOf
  rw [same]

/-- For these node and answer projections no valuation can establish
the raw-store clause. KeyVals already admits the original valuation. -/
theorem no_raw_state {R : Reader} {i : SafetyAssembly.Input R} {d : SafetyAssembly.Reading R}
    {ms : Nat → Machine SourcePt} {n s st f k j} (run : RunningFrame i.code i.env (ms n) s st f)
    (node : d.nodes f.point = some (k, j)) (x : Sym) (root : SRoot)
    (yes : R.answers i.src k j (.ltLen x ⟨root, [.deref]⟩) = true)
    (absent : lenOf (R.cells i.src) (fun _ => 0) (ms n).store f.readAct ⟨root, [.deref]⟩ = none) :
    ¬ i.MemberTurn d ms n := by
  intro turn
  have ok := turn.state s st f k j run node _ (KeyVals.refl _) (.ltLen x ⟨root, [.deref]⟩) rfl yes
  rw [Query.holds, length_eq _ _ (fun _ => 0), absent] at ok
  cases ok

private abbrev Reached (c : SiteCode) :=
  { m : Machine SourcePt // Reaches c {} (Machine.start c) m }

private def walk (c : SiteCode) : Nat → Reached c → List (Reached c)
  | 0, m => [m]
  | n + 1, m =>
    m :: match step : stepAt c {} m.val (.strand []) with
      | none => []
      | some u => walk c n ⟨u, m.property.tail (s := .strand []) step⟩

private def running (c : SiteCode) (m : Reached c) :
    Option { f : Frame SourcePt // ∃ st, RunningFrame c {} m.val [] st f } := do
  if ended : m.val.ended = none then
    match get : m.val.strand? [] with
    | none => none
    | some st =>
      match pending : st.pending, mode : st.mode, frames : st.frames with
      | [], .run, f :: rest => some ⟨f, st, m.property, ended, get, pending, mode, rest, frames⟩
      | _, _, _ => none
  else none

local instance : DecidableEq Ty := Ty.decEq

def inspect : Except String Unit := do
  let some (_, source, _) := referencePrograms.find? (·.1 == "through an iteration's copy") |
    throw "missing program"
  let some tree := DeclaredPlaces.treeOf source | throw "missing tree"
  let S := subject tree
  let some inp := ReadBodies.Fixtures.inputsFrom (Modules.Fixtures.Forms.headText ++
    source.replace "std::process::" "") | throw "missing typed inputs"
  let .ok bodies := ReadBodies.readLaunched inp S.code.sites | throw "missing body"
  let reached := walk S.code 200 ⟨Machine.start S.code, .refl _⟩
  let ms := reached.map Subtype.val
  let mut seen := []
  for u in reached do
    let some frame := running S.code u | continue
    let m := u.val
    let f := frame.val
    if f.point.pos != [2, 0, 1] || f.point.phase != 0 then continue
    let some w := f.point.inside | throw "no member"
    let some (fn, j) := S.code.nodeOf bodies f.point | throw "no node"
    let some b := bodies.prog[fn]? | throw "no function"
    let some node := b.nodes[j]? | throw "no assignment node"
    let some (.assign p _) := node.evs.head? | throw "first event is not an assignment"
    let [.deref, .index _ i] := p.steps | throw "wrong assignment path"
    let some x := b.syms.lookup i | throw "no offset name"
    let some (.owned (.int 64 false n)) := m.store.get? (Place.binding f.act x) | throw "missing i"
    let q := Query.ltLen i { p with steps := [.deref] }
    let val : Valuation := fun _ => n.toNat
    let raw := q.holds inp.tc val m.store f.readAct
    let own := q.holds inp.tc val m.store f.act
    let viewed := q.holds inp.tc val (m.asStatements S.code).store f.readAct
    let answer := prOfStates srcDerives noHeads bodies.prog
      (fun a k => if (a, k) == (fn, j) then S.state (SPt.of f.point) else none) fn j q
    unless !q.isApart && (lenOf inp.tc (fun _ => 0) m.store f.readAct { p with steps := [.deref] }).isNone do
      throw s!"unexpected length or apart query on iteration {n}"
    unless w.base == f.readAct && f.act != f.readAct && !i.keyed && answer && !raw && own && viewed do
      throw s!"iteration {n}, derived {answer}, raw {raw}, own {own}, viewed {viewed}"
    seen := seen ++ [n]
  unless seen == [0, 1, 2] && noneTaken ms && (ms.getLast?.bind (·.ended)).isSome do
    throw s!"incomplete run, found {seen}"

#eval show IO Unit from do
  if let .error why := inspect then throw (IO.userError why)

#print axioms no_raw_state

end MemberAnswers
