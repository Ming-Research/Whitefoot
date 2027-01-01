module

public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.StateProof.Compose
public import Whitefoot.StateProof.Extend
public import Whitefoot.StateProof.Writes
public import Whitefoot.DescribeProof.Forms.Taken

/-!
# An arrival part of the way along an edge stays covered (part L8, #2000)

`ActsTaken` speaks of the valuations a run admits, so what it says of an
arrival is of use where there is one. Each act formed in its state leaves one
where there was one before it (`acts_covered`). The arrival then has the entry
store, the joins and, but for the roots the acts place, the places it began
with (`acts_keep`, and `acts_back` from an arrival a run admits a valuation
at).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof

variable {σ : StateSetting}

theorem act_covered (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {act : Act σ}
    (formed : act.formedIn st = true) {a b : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (taken : ActTaken σ st v a b act) :
    ∃ w, CoversUnder σ (st.perform act) b w ∧ ActOutput st act v w := by
  cases act with
  | write root place w ver => exact (writeKeepsCovered σ st a b v root place w ver laws wf covers).1 formed taken
  | through ref place w ver => exact (writeKeepsCovered σ st a b v ref place w ver laws wf covers).2 formed taken
  | _ =>
    exact sourceFactsHold σ st a b v _ laws wf formed covers
      (by intro _ _ _ _ e; cases e) (by intro _ _ _ _ e; cases e) taken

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

/-- Every prefix, including one ending between the writes, retains a
covered input and the placement of roots it did not introduce. The
next prefix starts at the identical cut, with its origin intact. -/
theorem cuts_covered (laws : StateLaws σ) {acts : List (Act σ)} {a b : ExchangeOrigin.Cut σ}
    (taken : ActsTaken.At a acts b) (wf : a.st.WellFormed = true)
    (formed : a.st.actsFormed acts = true)
    (some_ : ∃ v, a.admits v ∧ CoversUnder σ a.st a.arrival v) :
    b.st.WellFormed = true ∧ (∃ v, b.admits v ∧ CoversUnder σ b.st b.arrival v) ∧
    b.arrival.entry = a.arrival.entry ∧ b.arrival.took = a.arrival.took ∧
    ∀ r, (∀ act ∈ acts, placed act ≠ some r) → b.arrival.place r = a.arrival.place r := by
  induction acts generalizing a with
  | nil =>
    cases taken.empty
    exact ⟨wf, some_, rfl, rfl, fun _ _ => rfl⟩
  | cons act acts ih =>
    obtain ⟨op, mid, rfl, step, tail⟩ := taken.uncons
    have state : mid.st = a.st.perform op.raw :=
      (show ActsTaken.At a [op.raw] mid from ⟨[op], rfl, step⟩).state
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have next : ∃ v, mid.admits v ∧ CoversUnder σ mid.st mid.arrival v := by
      rw [state]
      cases op with
      | act action =>
        have ok : a.st.actsFormed [action] = true := by
          exact Bool.and_eq_true_iff.mpr ⟨formed.1, rfl⟩
        exact (acts_covered laws (step.forget (acts := [action])) wf ok some_).2
      | finish site =>
        obtain ⟨v, input, cover⟩ := some_
        obtain ⟨u, holds, after, _⟩ := finish_input laws wf formed.1 step input cover
        exact ⟨u, holds, after⟩
    have well : mid.st.WellFormed = true := by
      rw [state]
      exact ((transfersExtend σ (fun _ _ => false) laws).2.1 _ _ wf formed.1).2
    obtain ⟨done, covered, entry, took, place⟩ := ih tail well (by rw [state]; exact formed.2) next
    obtain ⟨u, admits, _⟩ := next
    obtain ⟨_, _, _, _, _, one, _⟩ := step.from_one admits
    have kept : mid.arrival.entry = a.arrival.entry ∧ mid.arrival.took = a.arrival.took ∧
        ∀ r, placed op.raw ≠ some r → mid.arrival.place r = a.arrival.place r := by
      cases op with
      | act action =>
        simp only [ExchangeOrigin.Instruction.taken] at one
        exact act_keeps one
      | finish site =>
        simp only [ExchangeOrigin.Instruction.taken] at one
        exact ⟨one.kept.1, one.kept.2.2.1, fun r _ => congrFun one.kept.2.1 r⟩
    exact ⟨done, covered, entry.trans kept.1, took.trans kept.2.1, fun r off =>
      (place r fun x mem => off x (List.mem_cons_of_mem _ mem)).trans
        (kept.2.2 r (off op.raw List.mem_cons_self))⟩

theorem acts_keep (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (some_ : ∃ v, prior v ∧ CoversUnder σ st a v) :
    b.entry = a.entry ∧ b.took = a.took ∧ ∀ r, (∀ act ∈ acts, placed act ≠ some r) → b.place r = a.place r := by
  exact (cuts_covered laws (ActsTaken.At.ordinary taken) wf formed some_).2.2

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

end FormsProof

end Kernel
