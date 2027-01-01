module

public import Whitefoot.CoverCheck

/-! # The reference captured at a parameter root [STATE-2] -/

@[expose] public section

namespace Kernel.DescribeProof.HeldReferences

variable {σ : StateSetting}

/-- What a covering state says of a referent root: it holds what its parameter does, a
reference captured at the root's place. -/
theorem formal_captured {st : State σ} {v : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ st a v) {r ver : String}
    {d : FormalReads} (mem : (r, ver) ∈ st.roots) (formal : st.formal? r = some d) : ∃ p h ty,
      a.place r = some p ∧ contentIn (evalAll σ v st) d.capture = some h ∧
        contentIn (evalAll σ v st) (entryVerName d.parameter) = some h ∧ captureTyped σ ty d.mode a.entry p h = true := by
  obtain ⟨p, place, agree⟩ := cover.2.2.2.1 (r, ver) mem
  dsimp only at place agree
  unfold RootAgreement at agree
  rw [formal] at agree
  dsimp only at agree
  unfold formalAgreement at agree
  dsimp only at agree
  cases capture : contentIn (evalAll σ v st) d.capture with
  | none => simp [capture] at agree
  | some h =>
    rw [capture] at agree
    cases t1 : st.tyOf (entryVerName r) with
    | none => simp [t1] at agree
    | some ty =>
      cases t2 : st.tyOf ver with
      | none => simp [t1, t2] at agree
      | some current =>
        simp only [t1, t2, Bool.and_eq_true] at agree
        exact ⟨p, h, ty, place, rfl, (sameHeld_eq agree.1.1.1.1.1.2).symm, agree.1.1.1.1.2⟩

end Kernel.DescribeProof.HeldReferences
