module

public import Whitefoot.SafetyPremises.Ownership
public import Whitefoot.ViewsProof.Realized

@[expose] public section


namespace Kernel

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

end Kernel
