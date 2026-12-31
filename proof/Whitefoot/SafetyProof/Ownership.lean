module

public import Whitefoot.OwnProofs.MemberConclusions
public import Whitefoot.SafetyProof.Start

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The code realizes chapter 7's bodies: the conjuncts other chapters judge,
from the two views' agreement. -/
theorem codeRealizes (accepts : R.Accepts src) (h : OwnershipPremises w src env start received)
    (free : RaceFreeRuns (R.started src start received) env) :
    RealizesProgram (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src) w.nodeOf w.ownVal :=
  letI := R.bodyTypes src
  viewsRealize (Started SiteCode) SourcePt R.BodyTy R.Clause (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src)
    (R.functions src) (R.nodeStates src) w.views w.nodeOf w.ownVal accepts.ownership accepts.calls h.views
    (h.realizes free)

/-- Shared-state fit follows from the same independent ownership inputs
that give the handle count, up to the first taken launch. -/
theorem OwnershipPremises.contents (h : OwnershipPremises w src env start received)
    (accepts : R.Accepts src) (free : RaceFreeRuns (R.started src start received) env) :
    StateContentsFit (w.realized src env start received) :=
  InOrder.stateContentsFit_of_realizes (R := w.realized src env start received)
    (codeRealizes accepts h free) (h.holds free) h.constants (h.handles free) (h.quiet free)
    (h.walks free) (h.starts free) h.waits (h.types free) h.literals

end Kernel
