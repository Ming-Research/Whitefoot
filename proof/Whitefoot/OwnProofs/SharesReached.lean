module

public import Whitefoot.OwnProofs.HostSteps
public import Whitefoot.OwnProofs.Joins
public import Whitefoot.OwnProofs.OtherSteps
public import Whitefoot.OwnProofs.Owed
public import Whitefoot.OwnProofs.RowStepsAgree
public import Whitefoot.OwnProofs.ShiftsKeep
public import Whitefoot.OwnProofs.StartAgrees
public import Whitefoot.OwnProofs.StepShares
public import Whitefoot.OwnProofs.StepSharesBinds
public import Whitefoot.OwnProofs.StepSharesCalls
public import Whitefoot.OwnProofs.StepSharesClose
public import Whitefoot.OwnProofs.StepSharesOwed
public import Whitefoot.OwnProofs.StepSharesReturns
public import Whitefoot.OwnProofs.StepSharesWaits
public import Whitefoot.OwnProofs.TailSteps
public import Whitefoot.OwnProofs.TargetIdentities

/-!
# Both invariants at the reached machines

Every obligation of both invariants is proved. The induction on a run
(`allAgree_of_reached`) is given all of them here but a return's
(`ReturnAgrees`). `framesAgree` supplies that last premise with
`returnAgrees` (`ReturnStep.lean`).
-/

@[expose] public section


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
