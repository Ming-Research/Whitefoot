module

public import Whitefoot.DescribeStatements.Rows

@[expose] public section


namespace Kernel

variable {R : Reader}

/-- A live shared object that no strand holds has an owned value. The
value meets its type and its invariants at entry, at creation and when an
atomic statement hands it back. The composition passes `RowTakesActs` here.
`objectStatesKept_of_parts` needs the expression part separately to identify
the value the creating row installed (#2011). -/
def ObjectStatesKept : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → OthersAndAtomic → RowTakesActs →
    EveryDescribed fun R src env start m prior => R.ObjectStatesHold src env start (m :: prior)

end Kernel
