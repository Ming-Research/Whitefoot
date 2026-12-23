import Whitefoot.OwnProofs.OtherStrands
import Whitefoot.OwnProofs.RowAgrees
import Whitefoot.OwnProofs.ShareStep
import Whitefoot.OwnProofs.StepSharesWaits

/-!
# Part L4: the steps of a host call, an input and an end keep both invariants
-/

namespace Kernel

theorem endExecutionStepAgrees : EndExecutionStepAgrees := by
  sorry

theorem endExecutionStepShares : EndExecutionStepShares := by
  sorry

theorem inputStepAgrees : InputStepAgrees := by
  sorry

theorem inputStepShares : InputStepShares := by
  sorry

theorem hostCallStepAgrees : HostCallStepAgrees := by
  sorry

theorem hostCallStepShares : HostCallStepShares := by
  sorry

theorem hostResumeAgrees : HostResumeAgrees := by
  sorry

theorem hostResumeShares : HostResumeShares := by
  sorry

theorem stepsKeepStates : StepsKeepStates := by
  intro C P Ty _ _ R m m' src reach history step
  exact OpenStates.steps_fit reach history step sorry sorry sorry

theorem hostStepsAgree : HostStepsAgree := by
  intro C P Ty _ _ R m m' src reach history hsrc hstep
  cases src with
  | strand s => exact absurd rfl (hsrc s)
  | host s => sorry
  | terminate =>
    obtain ⟨_, hend, hrec, _, _, _⟩ := stepAt_terminate hstep
    exact ⟨hrec.trans history.agree.1, fun h => by simp [hend] at h⟩

theorem hostStepsShare : HostStepsShare := by
  intro C P Ty _ _ R m m' src reach history hsrc hstep
  cases src with
  | strand s => exact absurd rfl (hsrc s)
  | host s => sorry
  | terminate =>
    obtain ⟨_, hend, _, _, _, _⟩ := stepAt_terminate hstep
    exact fun h => by simp [hend] at h

end Kernel
