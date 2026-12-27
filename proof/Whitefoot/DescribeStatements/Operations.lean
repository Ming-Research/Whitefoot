import Whitefoot.DescribeStatements.Formed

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
