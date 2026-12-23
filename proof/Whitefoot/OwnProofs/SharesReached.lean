import Whitefoot.OwnProofs.Calls
import Whitefoot.OwnProofs.HostSteps
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.Owed
import Whitefoot.OwnProofs.StepShares
import Whitefoot.OwnProofs.StepSharesBinds
import Whitefoot.OwnProofs.StepSharesCalls
import Whitefoot.OwnProofs.StepSharesOwed
import Whitefoot.OwnProofs.StepSharesReturns
import Whitefoot.OwnProofs.StepSharesWaits
import Whitefoot.OwnProofs.TargetIdentities

/-!
# Both invariants at the reached machines

Every obligation of the second invariant, `Realized.AllShare`, is proved, so
the induction on a run (`allAgree_of_reached`) asks only for the frame
invariant's: those of a row step's controls and of a strand that waits, which
these theorems take as premises. The start's, the owed steps' and those of the
host and the inputs are proved.
-/

namespace Kernel

/-- Both invariants hold of every machine a realized run reaches and of every
machine before it (`Realized.AgreedRun`, whose `agree` and `share` give the
two at the machine itself), from the step obligations of the frame invariant
alone. -/
theorem allAgree_of_agreeing (hGoto : GotoStepAgrees) (hExit : ScopeExitStepAgrees)
    (hCreate : CreateStepAgrees) (hCall : CallEntryAgrees) (hRet : ReturnAgrees) (hOther : OtherStepsAgree)
    (hStartStep : StartStepAgrees) (hJoinStep : JoinStepAgrees) (hShareStep : ShareStepAgrees)
    (hBeginStep : AtomicBeginStepAgrees) (hEndStep : AtomicEndStepAgrees)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P)
    (hp : R.Reached m) : R.AgreedRun m :=
  allAgree_of_reached startAgrees owedStepAgrees hGoto hExit hCreate hCall hRet hOther hStartStep hJoinStep
    hShareStep hBeginStep hEndStep hostStepsAgree inputStepAgrees
    endExecutionStepAgrees hostCallStepAgrees hostResumeAgrees startShares owedStepShares gotoStepShares scopeExitStepShares
    createStepShares callEntryShares returnShares otherStepsShare startStepShares joinStepShares shareStepShares
    atomicBeginStepShares atomicEndStepShares hostStepsShare inputStepShares endExecutionStepShares hostCallStepShares
    hostResumeShares stepsKeepStates R m hp

/-- The frame invariant of every realized run, from its step obligations
alone. -/
theorem framesAgree_of_agreeing (hGoto : GotoStepAgrees) (hExit : ScopeExitStepAgrees)
    (hCreate : CreateStepAgrees) (hCall : CallEntryAgrees) (hRet : ReturnAgrees) (hOther : OtherStepsAgree)
    (hStartStep : StartStepAgrees) (hJoinStep : JoinStepAgrees) (hShareStep : ShareStepAgrees)
    (hBeginStep : AtomicBeginStepAgrees) (hEndStep : AtomicEndStepAgrees) : FramesAgree := by
  intro C P Ty _ _ R m hp
  exact (allAgree_of_agreeing hGoto hExit hCreate hCall hRet hOther hStartStep hJoinStep hShareStep hBeginStep
    hEndStep R m (Realized.reached_of_premises hp)).agree

end Kernel
