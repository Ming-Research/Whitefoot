module

public import Whitefoot.CallProof.RowCovered
public import Whitefoot.OwnProofs.CallMoves

/-!
# What no write of a call has covered is as it was when the callee began [EFF-2]

At each root of interest keep the edits under the written places. This gives
the entire content at a disjoint place, including references, and the head of
an aggregate even when its parts change. The last row is separate because the
control that follows it writes the destinations of the results.
-/

@[expose] public section


namespace Kernel
namespace CallProof

open CallWrites
open FrameStep (Edits)
open WritesUnder (Under)

variable {C P : Type} {Z : Root → Prop} {D : Place → Prop} {S s t : Store}

/-- Each root of `Z` changed only by edits under places of `D`. -/
def KeptOutside (Z : Root → Prop) (D : Place → Prop) (S s : Store) : Prop :=
  ∀ r, Z r → Edits (Under D) r S s

/-- A place apart from every written place keeps its whole content. -/
theorem KeptOutside.apart (kept : KeptOutside Z D S s) {q : Place} (root : Z q.root)
    (free : ∀ d, D d → d.overlaps q = false) : s.get? q = S.get? q := by
  apply Classical.byContradiction
  intro different
  obtain ⟨_, _, ⟨d, hd, over⟩, hit⟩ := (kept q.root root).changes rfl different
  exact Bool.false_ne_true ((ov_apart_of_covers (free d hd) over (ov_covers_refl q)).symm.trans hit)

/-- A place under no write keeps its head, even when a write is below it. -/
theorem KeptOutside.head (kept : KeptOutside Z D S s) {q : Place} (root : Z q.root)
    (free : ∀ d, D d → d.covers q = false) : RowKept.SameHead (S.get? q) (s.get? q) := by
  have edits := kept q.root root
  clear kept
  induction edits with
  | refl => exact .same _
  | @put _ _ p _ _ under _ put ih =>
    obtain ⟨d, hd, over⟩ := under
    have next := RowKept.Edit.head (q := q) (.inr ⟨_, put⟩)
      (fun hit => Bool.false_ne_true ((free d hd).symm.trans (ov_covers_trans over hit)))
    exact head_trans ih next
  | @same t u _ eq ih =>
    rw [FrameStep.get?_of_root (t := t) (t' := u) (q := q) eq]
    exact ih
where
  head_trans {x y z : Option Held} (a : RowKept.SameHead x y) (b : RowKept.SameHead y z) :
      RowKept.SameHead x z := by
    cases a with
    | same => exact b
    | agg h =>
      cases b with
      | same => exact .agg h
      | agg k => exact .agg (h.trans k)
    | keyed h =>
      cases b with
      | same => exact .keyed h
      | keyed k => exact .keyed (k.trans h)

/-- A cover of the written places suffices for the same conclusion. -/
theorem KeptOutside.widen (kept : KeptOutside Z D S s) {B : Place → Prop}
    (covers : ∀ d, D d → Z d.root → ∃ b, B b ∧ b.covers d = true) : KeptOutside Z B S s := by
  intro r hr
  refine (kept r hr).within ?_
  rintro p w ⟨d, hd, over⟩ root
  have eq : d.root = r := (ov_covers_iff.mp over).1.symm.trans root
  obtain ⟨b, hb, cov⟩ := covers d hd (eq.symm ▸ hr)
  exact ⟨b, hb, ov_covers_trans cov over⟩

/-- Add the edits of a row, before applying its control. -/
theorem row_outside {r : StrandReach} {row : Row P} {events : List RowEvent} {ctl : Control P}
    (ok : execRow r row s [] = .ok t events ctl) (bound : FrameStep.Bound s) (base : KeptOutside Z D S s)
    (placed : ∀ (k : Nat) (a : Access), (RowEvent.accesses events)[k]? = some a →
      a.writes = true → Z a.place.root → D a.place) :
    KeptOutside Z D S t := by
  intro root here
  refine (base root here).trans (((FrameStep.execRow_frame _ _ _ _ _ _ ok bound).2.2 root).within ?_)
  rintro p w ⟨a, v, mem, writes, rfl, _⟩ eq
  have listed : a ∈ RowEvent.accesses events := List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp listed
  exact ⟨a.place, placed k a at_ writes (eq.symm ▸ here), ov_covers_refl _⟩

/-- Each writing access among a step's events at a root of `Z` is covered. -/
def StepUnder (Z : Root → Prop) (D : Place → Prop) (m m' : Machine P) : Prop :=
  ∀ e ∈ stepEvents m m', ∀ a : Access, e.kind = .access a → a.writes = true → Z a.place.root → D a.place

/-- The edits from the start of the call to each turn before its last row. -/
theorem outside_kept [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {p j : Nat} (run : RunTo c env ms p)
    (standing : ∀ r, Z r → ∀ i, j ≤ i → i ≤ p → Standing r (ms i).store)
    (under : ∀ i, j ≤ i → i < p → StepUnder Z D (ms i) (ms (i + 1))) :
    ∀ n, j ≤ n → n ≤ p → KeptOutside Z D (ms j).store (ms n).store := by
  intro n le
  induction le with
  | refl => exact fun _ _ _ => .refl
  | @step n le ih =>
    intro upto r root
    have earlier := Nat.le_of_succ_le upto
    obtain ⟨src, step⟩ := run.2 n upto
    have rel := FrameStep.stepAt_rel (FrameStep.inv_reaches (run.started earlier) (FrameStep.inv_start c)) step
    refine (ih earlier r root).trans ((rel.edits r fun act name eq =>
      ⟨standing _ root n le earlier act name eq, standing _ root (n + 1) (Nat.le_succ_of_le le) upto act name eq⟩).within ?_)
    rintro p w ⟨e, he, a, kind, isWrite, rfl, _⟩ at_
    exact ⟨a.place, under n le upto e he a kind isWrite (at_.symm ▸ root), ov_covers_refl _⟩

end CallProof
end Kernel
