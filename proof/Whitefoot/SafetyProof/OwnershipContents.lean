module

public import Whitefoot.OwnProofs.MemberConclusions
public import Whitefoot.SafetyProof.Ownership

@[expose] public section

namespace Kernel

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- Shared-state fit follows from the same independent ownership inputs
that give the handle count, in an execution that launches nothing. -/
theorem OwnershipPremises.contents (h : OwnershipPremises w src env start received)
    (accepts : R.Accepts src) (free : RaceFreeRuns (R.started src start received) env)
    (never : LaunchesNone (R.started src start received) env) :
    StateContentsFit (w.realized src env start received) :=
  InOrder.stateContentsFit_of_realizes (R := w.realized src env start received)
    (codeRealizes accepts h free never) (h.holds free never) h.constants (h.handles free) (h.quiet free)
    (h.walks free) (h.starts free) h.waits (h.frozen free never) (h.types free) h.literals

end Kernel
