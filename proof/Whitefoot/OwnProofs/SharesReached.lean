import Whitefoot.OwnProofs.HostSteps
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.OtherSteps
import Whitefoot.OwnProofs.Owed
import Whitefoot.OwnProofs.RowStepsAgree
import Whitefoot.OwnProofs.ShiftsKeep
import Whitefoot.OwnProofs.StartAgrees
import Whitefoot.OwnProofs.StepShares
import Whitefoot.OwnProofs.StepSharesBinds
import Whitefoot.OwnProofs.StepSharesCalls
import Whitefoot.OwnProofs.StepSharesClose
import Whitefoot.OwnProofs.StepSharesOwed
import Whitefoot.OwnProofs.StepSharesReturns
import Whitefoot.OwnProofs.StepSharesWaits
import Whitefoot.OwnProofs.TailSteps
import Whitefoot.OwnProofs.TargetIdentities

/-!
# Both invariants at the reached machines

Every obligation of both invariants is proved. The induction on a run
(`allAgree_of_reached`) is given all of them here but a return's
(`ReturnAgrees`). `framesAgree` supplies that last premise with
`returnAgrees` (`ReturnStep.lean`).
-/

namespace Kernel

/-- Both invariants hold of every machine a realized run reaches and of every
machine before it (`SeqRun.AgreedRun`, whose `agree` and `share` give the
two at the machine itself), where returns keep the frame invariant. -/
theorem allAgree_of_agreeing (hRet : ReturnAgrees)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m : Machine P)
    (hp : R.Reached m) : R.AgreedRun m :=
  allAgree_of_reached startAgrees owedStepAgrees gotoStepAgrees scopeExitStepAgrees createStepAgrees
    callEntryAgrees tailStepAgrees hRet otherStepsAgree startStepAgrees joinStepAgrees shareStepAgrees closeStepAgrees
    atomicBeginStepAgrees atomicEndStepAgrees hostStepsAgree inputStepAgrees
    endExecutionStepAgrees hostCallStepAgrees hostResumeAgrees startShares owedStepShares gotoStepShares scopeExitStepShares
    createStepShares callEntryShares tailStepShares returnShares otherStepsShare startStepShares joinStepShares shareStepShares closeStepShares
    atomicBeginStepShares atomicEndStepShares hostStepsShare inputStepShares endExecutionStepShares hostCallStepShares
    hostResumeShares shiftsAgree shiftsShare stepsKeepStates R m hp

/-- The one-step result with all the preservation obligations discharged
except for the return lemma, supplied by the caller. -/
theorem agreedRun_step (hRet : ReturnAgrees)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m n : Machine P) (src : StepSource)
    (here : R.Reached m) (edge : R.Edge m src n) (history : R.AgreedRun m)
    (step : R.Goes m src n) : R.AgreedRun n :=
  agreedRun_step_of_obligations owedStepAgrees gotoStepAgrees scopeExitStepAgrees createStepAgrees
    callEntryAgrees tailStepAgrees hRet otherStepsAgree startStepAgrees joinStepAgrees shareStepAgrees closeStepAgrees
    atomicBeginStepAgrees atomicEndStepAgrees hostStepsAgree inputStepAgrees
    endExecutionStepAgrees hostCallStepAgrees hostResumeAgrees owedStepShares gotoStepShares scopeExitStepShares
    createStepShares callEntryShares tailStepShares returnShares otherStepsShare startStepShares joinStepShares shareStepShares closeStepShares
    atomicBeginStepShares atomicEndStepShares hostStepsShare inputStepShares endExecutionStepShares hostCallStepShares
    hostResumeShares shiftsAgree shiftsShare stepsKeepStates R m n src here edge history step

/-- The frame invariant of every realized run, where returns keep it. -/
theorem framesAgree_of_agreeing (hRet : ReturnAgrees) : FramesAgree := by
  intro C P Ty _ _ R m hp
  exact (allAgree_of_agreeing hRet R m (SeqRun.reached_of_premises hp)).agree

theorem framesAgree : FramesAgree := framesAgree_of_agreeing returnAgrees

#print axioms framesAgree

end Kernel
