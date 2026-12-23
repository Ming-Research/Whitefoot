import Whitefoot.OwnProofs.OtherStrands
import Whitefoot.OwnProofs.RowAgrees
import Whitefoot.OwnProofs.ShareStep
import Whitefoot.OwnProofs.StepSharesWaits

/-!
# Part L4, block F, part 1 (#819): the steps of a host call, an input and an end

Part 2 covers `WritesUnderRow` and `EffectCover` in `Cover.lean` (#929).
Part 3 covers `CallEntryAgrees` of every program in `CallSteps.lean` (#930,
#1796), which joins `CallEntry.lean`, `CallHistory.lean`, `CallWaits.lean` and
`CallReturn.lean`, and `ReturnAgrees` of every program in `ReturnStep.lean`
(#1797), which writes the result by `UpdateReturn.lean` (#1674).
Part 4 shares the argument and resume-edge corrections (#931) between
the waiting and call aliasing proofs. The call checks and lemmas in
`Waiting.lean` (#1082) support the stack order (#1146) used by
`SuspendedFramesAgree` (#1144) and by `createKeepsSuspended` (#1145), which
`WaitingCreate.lean` proves of every program.
`CallAliasing` in `Aliasing.lean` (#1147) uses what one call selects for
its callee in `CallCover.lean` (#1148).
`research/investigations/spec-redesign/LEAN-L4.md`, "Block F's parts", gives
what each proves and may take as a premise.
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
