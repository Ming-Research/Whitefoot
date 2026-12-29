import Fixtures.MemberProbe
import Whitefoot.ConcurrencyProof.VariedStore

/-! # Which member, copy and sibling accesses a comparison admits -/

namespace OrderedCellProbe
open Kernel DerivedSites MemberProbe

def ordered : Env := ({} : Env).inOrder

def nextSite (c : SiteCode) : Nat → Machine SourcePt → Option (Machine SourcePt × Cell)
  | 0, _ => none
  | n+1, m => do
    let st ← m.strand? []
    guard (st.id == [])
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ (.overlap members [cl] _) =>
        guard (f.origin == [] && members.length == 2 && cl.elements.isNone)
        return (m, cl)
      | _ => nextSite c n (← stepBy c ordered m [])
    | _, _, _ => nextSite c n (← stepBy c ordered m [])

def snapshot (f : Frame SourcePt) := (f.point, f.act, f.dests, f.children, f.origin)

def finishOne (c : SiteCode) (rest : List (Frame SourcePt)) :
    Nat → Machine SourcePt → Option (Machine SourcePt)
  | 0, _ => none
  | n+1, m => do
    let st ← m.strand? []
    if st.frames.length ≤ rest.length then
      guard (st.frames.map snapshot == rest.map snapshot)
      return m
    finishOne c rest n (← stepBy c ordered m [])

-- The origin and activation tests in CellsAccumulate, at a fresh frame.
def selected (m _after : Machine SourcePt) (g : Frame SourcePt) (k : Nat) : Bool :=
  g.origin == [(m.counts []).started + k] && g.act == (g.origin, 0)

def checkPair (first second : String) (markFirst : Bool) : IO Unit := do
  let src := mainOf (["  let s = 10_u64;"] ++ times 2 [first] ++ times 2 [second])
  let c := siteCodeOf (codeOf src)
  let some (m, a) := nextSite c fuel (Machine.start c) | throw <| IO.userError "missing first launch"
  let some m₀ := stepBy c ordered m [] | throw <| IO.userError "first launch stuck"
  let some (later, b) := nextSite c fuel m₀ | throw <| IO.userError "missing second launch"
  let some m₁ := stepBy c ordered later [] | throw <| IO.userError "second launch stuck"
  let some st := m₁.strand? [] | throw <| IO.userError "lost strand"
  let g :: rest := st.frames | throw <| IO.userError "lost frames"
  let p := Place.binding ([], 0) (binderName "s" [0])
  unless a.cell == p && b.cell == p && g.origin == [(m.counts []).started + 2] &&
      g.act == (g.origin, 0) && !(m₁.trace.any fun e => g.origin.isPrefixOf e.origin) &&
      m₁.members.contains (g.origin, ⟨[], (m.counts []).sites + 1, 0, false⟩) &&
      !m₀.members.any (fun pair => pair.1 == g.origin) do
    throw <| IO.userError s!"wrong launch {reprStr m₁.members}"
  let isMark := fun (cl : Cell) => match cl.family with
    | .mark v => Held.owned v == MemberProbe.u64V 7
    | _ => false
  let isAdd := fun (cl : Cell) => match cl.family with
    | .op z op => Held.owned z == MemberProbe.u64V 0 && Held.owned (op (.int 64 false 1) z) == MemberProbe.u64V 1
    | _ => false
  unless (if markFirst then isMark a && isAdd b else isAdd a && isMark b) do
    throw <| IO.userError "wrong families"
  for i in [0, 1] do
    let some store := m₁.store.put p (some (MemberProbe.u64V i)) | throw <| IO.userError "put failed"
    let some out := finishOne c rest fuel { m₁ with store } | throw <| IO.userError "return failed"
    unless out.store.get? p == some (MemberProbe.u64V (if markFirst then i + 1 else 7)) do
      throw <| IO.userError "wrong member result"

  if selected m m₀ g 2 then
    throw <| IO.userError "a later launch supplied the first launch's member"

#eval checkPair "    set s = 7_u64;" addOne true
#eval checkPair addOne "    set s = 7_u64;" false
end OrderedCellProbe

namespace CopyStartProbe
open Kernel

def cl : Cell := {
  cell := .binding ([], 0) "a", family := .mark (.int 64 false 7),
  elements := some { steps := [some 0] } }
def dest := copyPlace ([0], 0) 0
def slot : Place := ⟨dest.root, [0, 0]⟩
def good : Store := ({ acts := [([0], 0)] } : Store).setRoot dest.root cl.initialCopy
def wrong : Held := .owned (.agg false 0 (.full (.keyed (.cell 0 .nil (.nil (.map false)))) .nil))
def bad := good.setRoot dest.root (some wrong)
def b : MemberSite Unit := {
  before := {}, starter := { id := [], frames := [] }, frame := { point := (), act := ([], 0), origin := [] }
  entries := [((), [])], cells := [cl], next := (), store := {}, start := { store := good } }

theorem admitsBad (T : Place → Owned → Prop) : b.CopyStarts T [0] bad := by
  refine ⟨.inr ⟨fun _ => some wrong, rfl⟩, ?_⟩
  rintro ⟨i, sub, p, f⟩ ⟨c, at_, _, fam, part⟩
  change [cl][i]? = some c at at_
  cases i with
  | succ i => simp at at_
  | zero =>
    have eq : c = cl := (Option.some.inj at_).symm
    subst c
    change f = cl.family at fam
    subst f
    change ∃ n, (decide (0 = n) && true) = true ∧ p = ⟨cl.cell.root, [0]⟩ ∧ sub = [n, 0] at part
    obtain ⟨n, hn, _, rfl⟩ := part
    have h : 0 = n := by simpa using hn
    subst n
    refine ⟨True.intro, .inl ?_, .inr ?_⟩
    · change bad.get? slot = none
      decide +kernel
    · change bad.placeExists slot = true
      decide +kernel

def mark (s : Store) : Bool :=
  let r : StrandReach := { redirect := [(cl.places, dest)] }
  let target : Place := ⟨cl.cell.root, [0]⟩
  match execRow r (.write target (MemberProbe.u64V 7) (.finish (.goto ()))) s [] with
  | .ok t _ _ => t.get? slot == some (MemberProbe.u64V 7)
  | _ => false

#guard good.placeExists slot && bad.placeExists slot && (good.get? slot).isNone && (bad.get? slot).isNone
#guard (good.put slot (some (MemberProbe.u64V 7))).isSome && (bad.put slot (some (MemberProbe.u64V 7))).isNone
#guard mark good && !mark bad
example (T : Place → Owned → Prop) : ¬ b.CopyStarts T [0] bad := by
  intro h
  have part : (CellPart.mk 0 [0, 0] ⟨cl.cell.root, [0]⟩ cl.family).In b.cells :=
    ⟨cl, rfl, rfl, rfl, 0, rfl, rfl, rfl⟩
  have allowed := (h.2 _ part).2.2
  change [0, 0] = ([] : List Nat) ∨ bad.placeExists slot = true at allowed
  revert allowed
  decide +kernel
end CopyStartProbe

namespace SiblingRead
open Kernel

def count : Place := ⟨.binding ([], 0) "s", [0]⟩
def other : Place := ⟨count.root, [1]⟩
def parent : Place := ⟨count.root, []⟩

def observed (p : Place) : Machine Unit :=
  { trace := #[{ strand := [], origin := [], kind := .access { kind := .read, place := p } }] }

def quiet (p : Place) : Prop :=
  Varied.Quiet (fun r => r == count.root) 0 (observed p)

example : quiet other := by
  simp [quiet, Varied.Quiet, observed, other, count]

example : ¬ quiet parent ∧ ¬ quiet count := by
  simp [quiet, Varied.Quiet, observed, parent, count]

end SiblingRead
