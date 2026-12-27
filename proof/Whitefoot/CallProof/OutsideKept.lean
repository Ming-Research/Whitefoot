import Whitefoot.CallProof.RowCovered
import Whitefoot.OwnProofs.CallMoves
import Whitefoot.OwnProofs.RowSteps

/-!
# What no write of a call has covered is as it was when the callee began [EFF-2]

`S` is a store an execution had, `D` holds of places, and `Z` of the roots of
interest. Where each write made since `S` at a root of `Z` lies under a place of
`D`, a place at such a root that no place of `D` covers has one node in `S` and
now (`SameNode`): over the accesses of one row (`row_outside`) and over the turns
of an execution (`outside_kept`).
-/

namespace Kernel
namespace CallProof

open CallWrites
open FrameStep (Edits WrittenAt)

variable {C P : Type}

/-- The place has one node in the two stores: one shape and one scalar, or a
value in neither. -/
def SameNode (S s : Store) (p : Place) : Prop := (ownedAt S p).map Owned.node = (ownedAt s p).map Owned.node

/-- A place of `D` covers `p`. -/
def UnderWritten (D : Place → Prop) (p : Place) : Prop := ∃ d, D d ∧ d.covers p = true

theorem UnderWritten.trans {D : Place → Prop} {p q : Place} (h : UnderWritten D p) (cov : p.covers q = true) :
    UnderWritten D q := by
  obtain ⟨d, hd, c⟩ := h
  exact ⟨d, hd, ov_covers_trans c cov⟩

theorem SameNode.refl (S : Store) (p : Place) : SameNode S S p := rfl

theorem SameNode.trans {S s t : Store} {p : Place} (h : SameNode S s p) (k : SameNode s t p) : SameNode S t p :=
  Eq.trans h k

/-- At each root of `Z`, a place that no place of `D` covers has one node in
the two stores. -/
def KeptOutside (Z : Root → Prop) (D : Place → Prop) (S s : Store) : Prop :=
  ∀ q, Z q.root → ¬ UnderWritten D q → SameNode S s q

/-- Each write at a root of `Z` lies under a place of `D`. -/
def WritesUnder (Z : Root → Prop) (D : Place → Prop) (accs : List Access) : Prop :=
  ∀ a ∈ accs, a.writes = true → Z a.place.root → UnderWritten D a.place

variable {Z : Root → Prop} {D : Place → Prop} {S : Store}

/-- One put at a place under `D`, or at no root of `Z`, keeps what is outside. -/
theorem KeptOutside.put {s t : Store} {p : Place} {w : Option Held} (h : KeptOutside Z D S s)
    (put : s.put p w = some t) (under : Z p.root → UnderWritten D p) : KeptOutside Z D S t := by
  intro q hq out
  refine (h q hq out).trans (Eq.symm (StateProof.FollowsProof.node_put put ?_))
  cases over : p.covers q with
  | false => rfl
  | true =>
    have root : q.root = p.root := (ov_covers_iff.mp over).1
    exact absurd ((under (root ▸ hq)).trans over) out

/-- Writes at one root, each under a place of `D`, keep what is outside there. -/
theorem kept_edits {W : Place → Option Held → Prop} {r : Root} {s t : Store} (ed : Edits W r s t)
    (under : ∀ p w, W p w → p.root = r → UnderWritten D p) {q : Place} (root : q.root = r)
    (out : ¬ UnderWritten D q) : SameNode s t q := by
  induction ed with
  | refl => exact .refl _ _
  | @put t u p w _ here at_ put ih =>
    refine ih.trans (Eq.symm (StateProof.FollowsProof.node_put put ?_))
    cases over : p.covers q with
    | false => rfl
    | true => exact absurd ((under p w here at_).trans over) out
  | @same t u _ eq ih =>
    refine ih.trans ?_
    unfold SameNode ownedAt
    rw [FrameStep.get?_of_root (t := t) (t' := u) (by rw [root]; exact eq)]

/-- **Over a row.** `start` runs from the store `initial`, where what is outside
is as in `S`. If each write lies under `D` wherever those before it do and what
is outside was still kept, all of them do, and what is outside is kept. -/
theorem row_outside {r : StrandReach} {point : P} {start : Row P} {initial final : Store} {events : List RowEvent}
    {ctl : Control P} (ok : execRow r start initial [] = .ok final events ctl) (base : KeptOutside Z D S initial)
    (placed : ∀ (k : Nat) (a : Access) (now : Store), (RowEvent.accesses events)[k]? = some a →
      start.storeBefore r point initial k = some now → a.writes = true → Z a.place.root → KeptOutside Z D S now →
      WritesUnder Z D ((RowEvent.accesses events).take k) → UnderWritten D a.place) :
    KeptOutside Z D S final ∧ WritesUnder Z D (RowEvent.accesses events) := by
  refine execRow_induction r start initial final events ctl ok
    (fun s acc => KeptOutside Z D S s ∧ WritesUnder Z D (RowEvent.accesses acc)) ⟨base, fun a ha => ?_⟩ ?_
  · simp [RowEvent.accesses] at ha
  · intro row s acc a added next t path move rest old
    obtain ⟨kept, under⟩ := old
    obtain ⟨more, all⟩ := own_execRow_extends r _ _ _ _ _ _ rest
    have accs : RowEvent.accesses events = RowEvent.accesses acc ++ a :: RowEvent.accesses more := by
      rw [all, RowEvent.accesses_append, RowEvent.accesses_append, move.one_access, List.append_assoc]
      rfl
    have here : (RowEvent.accesses events)[(RowEvent.accesses acc).length]? = some a := by
      rw [accs, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have before : (RowEvent.accesses events).take (RowEvent.accesses acc).length = RowEvent.accesses acc := by
      rw [accs, List.take_left]
    have this : a.writes = true → Z a.place.root → UnderWritten D a.place := fun writes root =>
      placed _ a s here (path.storeBefore (point := point)) writes root kept (before.symm ▸ under)
    refine ⟨?_, fun b hb writes root => ?_⟩
    · rcases move.storeEffect with ⟨same, _⟩ | ⟨v, put, kind, _⟩
      · rw [same]
        exact kept
      · exact kept.put put (this (by simp [Access.writes, kind]))
    · rw [RowEvent.accesses_append, move.one_access] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact under b hb writes root
      · obtain rfl := List.mem_singleton.mp hb
        exact this writes root

/-- Each writing access among a step's events, at a root of `Z`, lies under a
place of `D`. -/
def StepUnder (Z : Root → Prop) (D : Place → Prop) (m m' : Machine P) : Prop :=
  ∀ e ∈ stepEvents m m', ∀ a : Access, e.kind = .access a → a.writes = true → Z a.place.root → UnderWritten D a.place

/-! ## Over the turns of an execution -/

/-- **Over the turns of an execution.** From turn `j` to turn `n`, where the
activation of each binding of `Z` stands: if each step writes only under `D`
where what is outside was still kept before it, what is outside is kept. -/
theorem outside_kept [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {p j : Nat} (run : RunTo c env ms p)
    (standing : ∀ r, Z r → ∀ i, j ≤ i → i ≤ p → Standing r (ms i).store)
    (under : ∀ i, j ≤ i → i < p → KeptOutside Z D (ms j).store (ms i).store → StepUnder Z D (ms i) (ms (i + 1))) :
    ∀ n, j ≤ n → n ≤ p → KeptOutside Z D (ms j).store (ms n).store := by
  intro n
  induction n with
  | zero =>
    intro le _ q _ _
    obtain rfl := Nat.le_zero.mp le
    exact .refl _ _
  | succ n ih =>
    intro le upto
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact fun q _ _ => .refl _ _
    have le' : j ≤ n := Nat.le_of_lt_succ lt
    have old := ih le' (Nat.le_of_succ_le upto)
    have writes := under n le' upto old
    obtain ⟨src, step⟩ := run.2 n upto
    have rel := FrameStep.stepAt_rel
      (FrameStep.inv_reaches (run.started (Nat.le_of_succ_le upto)) (FrameStep.inv_start c)) step
    intro q root out
    refine (old q root out).trans ?_
    refine kept_edits (rel.edits q.root fun act name eq =>
      ⟨standing _ root n le' (Nat.le_of_succ_le upto) act name eq, standing _ root (n + 1) le upto act name eq⟩)
      (fun p w here at_ => ?_) rfl out
    obtain ⟨e, he, a, kind, isWrite, rfl, _⟩ := here
    exact writes e he a kind isWrite (at_ ▸ root)

end CallProof
end Kernel
