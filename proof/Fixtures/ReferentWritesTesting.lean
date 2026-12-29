import Whitefoot.DescribeProof.ReferentVersions.Occupied
import Whitefoot.DescribeProof.ReferentVersions.CallValidity

/-! # Occupied writes and fixed parameters across calls (#2263) -/

namespace ReferentWritesTesting

open Kernel Kernel.ReferentVersions

example : EndedStayEnded := endedStayEnded
-- The conditional provider cannot discharge the open universal claim.
example : StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays →
    ReferencesSelect → ReferentsTyped → EveryDescribed fun R src env start m prior =>
      R.NoLengthReferences src → R.NoEntrySelections src → ThroughWritesFilled R src env start m prior :=
  writtenReferentsThere_of

example (provider : WrittenReferentsThere) : WrittenReferentsThere := by
  fail_if_success exact writtenReferentsThere_of
  exact provider

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
  {ref : String} {path : SPath} {wk : WriteKind} {t : RefTarget} {p : Place} {c : Option Held}

example (hit : throughPlace σ st v a.store ref t path = some p)
    (gives : WriteGives st (evalAll σ v st) c wk) (empty : ownedAt a.store p = none) :
    ¬ ThroughFilled st v a ref path wk := by
  intro filled
  have occupied := (filled t p c hit gives).2
  rw [empty] at occupied
  cases occupied

example (hit : throughPlace σ st v a.store ref t path = some p)
    (gives : WriteGives st (evalAll σ v st) c wk) (bad : ∀ y, c ≠ some (.owned y)) :
    ¬ ThroughFilled st v a ref path wk := by
  intro filled
  obtain ⟨y, eq⟩ := (filled t p c hit gives).1
  exact bad y eq

#print axioms Kernel.ReferentVersions.endedStayEnded
#print axioms Kernel.writtenReferentsThere_of

end ReferentWritesTesting
