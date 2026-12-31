module

public import Whitefoot.DescribeStatements.Formed

/-!
Acceptance excludes each undefined operation site. `DescribeProof/Operations.lean` proves this statement (#2002).
-/

@[expose] public section


namespace Kernel

variable {R : Reader}

/-- Acceptance excludes every site that is undefined: it derived each
operation's Domain, each subscript's bound and each run's endpoints in the
state before it, and a run's arrivals are covered by the states
(`StepStaysCovered`). #2002. -/
def AcceptedOperationsDefined : Prop :=
  StepStaysCovered → AcceptedCodeFormed → ∀ (R : Reader) (src : SourceProgram), R.Accepts src → R.Reads src →
    StateLaws (R.setting src) → DerivesSound (R.setting src) (R.derives src) → ¬ R.SiteReached src

end Kernel
