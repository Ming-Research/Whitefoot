import Whitefoot.DescribeProof.Forms.Acts
import Whitefoot.DescribeProof.Forms.Evaluating
import Whitefoot.StateProof.Edges
import Whitefoot.StateProof.Extend
import Whitefoot.StateProof.Values
import Whitefoot.StateProof.ValuesFor
import Whitefoot.StateProof.Writes

/-!
# An arrival part of the way along an edge stays covered (part L8, #2000)

`ActsTaken` speaks of the valuations a run admits, so what it says of an
arrival is of use where there is one. Each act formed in its state leaves one
where there was one before it (`acts_covered`). The arrival then has the entry
store, the joins and, but for the roots the acts place, the places it began
with (`acts_keep`, and `acts_back` from an arrival a run admits a valuation
at).
-/

namespace Kernel

namespace FormsProof

open StateProof

variable {σ : StateSetting}

theorem act_covered (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {act : Act σ}
    (formed : act.formedIn st = true) {a b : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (taken : ActTaken σ st v a b act) :
    ∃ w, CoversUnder σ (st.perform act) b w ∧ ActOutput st act v w := by
  have facts : SourceFactsHold := sourceFactsHold_of_pieces (ValueActs.valueActsCovered transfersExtend)
    (edgeActsCovered_of transfersExtend valuesForCovered)
  cases act with
  | write root place w ver => exact (writeKeepsCovered σ st a b v root place w ver laws wf covers).1 formed taken
  | through ref place w ver => exact (writeKeepsCovered σ st a b v ref place w ver laws wf covers).2 formed taken
  | _ =>
    exact facts σ st a b v _ laws wf formed covers (by intro _ _ _ _ e; cases e) (by intro _ _ _ _ e; cases e) taken

/-- The root an act gives a place of its own. -/
def placed : Act σ → Option String
  | .declare _ root _ _ => some root
  | .atomic root _ _ _ => some root
  | _ => none

theorem act_keeps {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {v : SValuation}
    (taken : ActTaken σ st v a b act) :
    b.entry = a.entry ∧ b.took = a.took ∧ ∀ r, placed act ≠ some r → b.place r = a.place r := by
  have same : b = a → b.entry = a.entry ∧ b.took = a.took ∧ ∀ r, placed act ≠ some r → b.place r = a.place r := by
    rintro rfl
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  cases act with
  | write root place w ver =>
    obtain ⟨_, _, _, _, _, _, ⟨entry, place, took, _⟩, _⟩ := taken
    exact ⟨entry, took, fun r _ => by rw [place]⟩
  | through ref place w ver =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨entry, place, took, _⟩, _⟩ := taken
    exact ⟨entry, took, fun r _ => by rw [place]⟩
  | declare x root y ver =>
    obtain ⟨_, _, _, entry, took, place, _⟩ := taken
    exact ⟨entry, took, fun r ne => place r fun e => ne (by rw [e]; rfl)⟩
  | atomic root ver ty site =>
    obtain ⟨_, _, _, entry, took, place, _⟩ := taken
    exact ⟨entry, took, fun r ne => place r fun e => ne (by rw [e]; rfl)⟩
  | branch c truth site => exact same taken.2.2
  | leave root =>
    have left := taken.1
    exact ⟨congrArg (·.entry) left, congrArg (·.took) left, fun r _ => congrArg (·.place r) left⟩
  | _ => exact same taken.1

/-- Where the run admits a valuation before the acts, it admits one after them,
and the state after them is well formed. -/
theorem acts_covered (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (some_ : ∃ v, prior v ∧ CoversUnder σ st a v) :
    (st.applyAll acts).WellFormed = true ∧ ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v := by
  induction taken with
  | nil => exact ⟨wf, some_⟩
  | cons st act acts a a' a'' prior out here rest ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨v, holds, covers⟩ := some_
    obtain ⟨batch, fresh, one⟩ := here v holds covers
    obtain ⟨w, covered, output⟩ := act_covered laws wf formed.1 (coversUnder_supply batch fresh covers) one
    exact ih ((transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1).2 formed.2
      ⟨w, ⟨v, batch, holds, covers, fresh, one, output⟩, covered⟩
  | known st act acts a a' a'' prior x h out value here rest ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨v, holds, covers⟩ := some_
    obtain ⟨batch, fresh, one, content⟩ := here v holds covers
    obtain ⟨w, covered, output⟩ := act_covered laws wf formed.1 (coversUnder_supply batch fresh covers) one
    exact ih ((transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1).2 formed.2
      ⟨w, ⟨⟨v, batch, holds, covers, fresh, one, output⟩, (output.2 x value).symm.trans content⟩, covered⟩

theorem acts_keep (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (some_ : ∃ v, prior v ∧ CoversUnder σ st a v) :
    b.entry = a.entry ∧ b.took = a.took ∧ ∀ r, (∀ act ∈ acts, placed act ≠ some r) → b.place r = a.place r := by
  induction taken with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons st act acts a a' a'' prior out here rest ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨v, holds, covers⟩ := some_
    obtain ⟨batch, fresh, one⟩ := here v holds covers
    obtain ⟨w, covered, output⟩ := act_covered laws wf formed.1 (coversUnder_supply batch fresh covers) one
    obtain ⟨entry, took, place⟩ := act_keeps one
    obtain ⟨entry', took', place'⟩ := ih ((transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1).2
      formed.2 ⟨w, ⟨v, batch, holds, covers, fresh, one, output⟩, covered⟩
    exact ⟨entry'.trans entry, took'.trans took, fun r off => (place' r fun x mem => off x (List.mem_cons_of_mem _ mem)).trans
      (place r (off act List.mem_cons_self))⟩
  | known st act acts a a' a'' prior x h out value here rest ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨v, holds, covers⟩ := some_
    obtain ⟨batch, fresh, one, content⟩ := here v holds covers
    obtain ⟨w, covered, output⟩ := act_covered laws wf formed.1 (coversUnder_supply batch fresh covers) one
    obtain ⟨entry, took, place⟩ := act_keeps one
    obtain ⟨entry', took', place'⟩ := ih ((transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1).2
      formed.2 ⟨w, ⟨⟨v, batch, holds, covers, fresh, one, output⟩, (output.2 x value).symm.trans content⟩, covered⟩
    exact ⟨entry'.trans entry, took'.trans took, fun r off => (place' r fun x mem => off x (List.mem_cons_of_mem _ mem)).trans
      (place r (off act List.mem_cons_self))⟩

/-- Where a run admits a valuation after the acts it admitted one before them,
and the arrival has kept its entry, its joins and the places the acts do not
give. -/
theorem acts_back {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (some_ : ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v) :
    (∃ v, prior v ∧ CoversUnder σ st a v) ∧ b.entry = a.entry ∧ b.took = a.took ∧
      ∀ r, (∀ act ∈ acts, placed act ≠ some r) → b.place r = a.place r := by
  induction taken with
  | nil => exact ⟨some_, rfl, rfl, fun _ _ => rfl⟩
  | cons st act acts a a' a'' prior out here rest ih =>
    obtain ⟨⟨w, from_, _⟩, entry', took', place'⟩ := ih some_
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps from_
    obtain ⟨batch, _, one⟩ := here v holds covers
    obtain ⟨entry, took, place⟩ := act_keeps one
    exact ⟨⟨v, holds, covers⟩, entry'.trans entry, took'.trans took, fun r off =>
      (place' r fun x mem => off x (List.mem_cons_of_mem _ mem)).trans (place r (off act List.mem_cons_self))⟩
  | known st act acts a a' a'' prior x h out _ here rest ih =>
    obtain ⟨⟨w, from_, _⟩, entry', took', place'⟩ := ih some_
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps from_.1
    obtain ⟨batch, _, one, _⟩ := here v holds covers
    obtain ⟨entry, took, place⟩ := act_keeps one
    exact ⟨⟨v, holds, covers⟩, entry'.trans entry, took'.trans took, fun r off =>
      (place' r fun x mem => off x (List.mem_cons_of_mem _ mem)).trans (place r (off act List.mem_cons_self))⟩

theorem actsFormed_append (st : State σ) (xs ys : List (Act σ)) :
    st.actsFormed (xs ++ ys) = (st.actsFormed xs && (st.applyAll xs).actsFormed ys) := by
  induction xs generalizing st with
  | nil => simp [State.actsFormed, State.applyAll]
  | cons x xs ih =>
    show (x.formedIn st && (st.perform x).actsFormed (xs ++ ys)) = _
    rw [ih, ← Bool.and_assoc]
    rfl

/-- The acts formed in a state leave it well formed. -/
theorem acts_wellFormed (laws : StateLaws σ) {acts : List (Act σ)} {st : State σ} (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) : (st.applyAll acts).WellFormed = true :=
  DescribeProof.Formed.applyAll_wellFormed (fun st act => (transfersExtend σ (fun _ _ => false) laws).2.1 st act)
    acts st wf formed

theorem unplaced {acts : List (Act σ)} (h : DescribeProof.Formed.Rootless acts) (r : String) :
    ∀ act ∈ acts, placed act ≠ some r := by
  intro act mem
  have rootless := h act mem
  revert rootless
  cases act <;> simp [DescribeProof.Formed.rooting, placed]

end FormsProof

end Kernel
