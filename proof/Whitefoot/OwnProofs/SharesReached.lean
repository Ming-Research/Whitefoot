import Whitefoot.OwnProofs.Calls
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.OtherSteps
import Whitefoot.OwnProofs.Owed
import Whitefoot.OwnProofs.RowStepsAgree
import Whitefoot.OwnProofs.StepShares
import Whitefoot.OwnProofs.StepSharesBinds
import Whitefoot.OwnProofs.StepSharesCalls
import Whitefoot.OwnProofs.StepSharesOwed
import Whitefoot.OwnProofs.StepSharesReturns
import Whitefoot.OwnProofs.StepSharesWaits
import Whitefoot.OwnProofs.TargetIdentities

/-!
# Both invariants at the reached machines

Every obligation of the second invariant, `Realized.AllShare`, is proved, and
every one of the frame invariant but a call's and a return's
(`CallEntryAgrees`, `ReturnAgrees`). So the induction on a run
(`allAgree_of_reached`) asks for those two, which these theorems take as
premises.
-/

namespace Kernel

/-- Both invariants hold of every machine a realized run reaches and of every
machine before it (`Realized.AgreedRun`, whose `agree` and `share` give the
two at the machine itself), where calls and returns keep the frame
invariant. -/
theorem allAgree_of_agreeing (hCall : CallEntryAgrees) (hRet : ReturnAgrees)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P)
    (hp : R.Reached m) : R.AgreedRun m :=
  allAgree_of_reached startAgrees owedStepAgrees gotoStepAgrees scopeExitStepAgrees createStepAgrees hCall hRet
    otherStepsAgree startStepAgrees joinStepAgrees shareStepAgrees atomicBeginStepAgrees atomicEndStepAgrees
    hostStepsAgree startShares owedStepShares gotoStepShares scopeExitStepShares createStepShares callEntryShares
    returnShares otherStepsShare startStepShares joinStepShares shareStepShares atomicBeginStepShares
    atomicEndStepShares hostStepsShare R m hp

/-- The frame invariant of every realized run, where calls and returns keep
it. -/
theorem framesAgree_of_agreeing (hCall : CallEntryAgrees) (hRet : ReturnAgrees) : FramesAgree := by
  intro C P Ty _ _ R m hp
  exact (allAgree_of_agreeing hCall hRet R m (Realized.reached_of_premises hp)).agree

end Kernel
