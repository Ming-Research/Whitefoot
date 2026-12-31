module

public import Whitefoot.DescribeStatements.Entries
public import Whitefoot.DescribeStatements.Objects
public import Whitefoot.DescribeStatements.Operations
public import Whitefoot.DescribeStatements.Sites
public import Whitefoot.DescribeStatements.StartedCalls

@[expose] public section


namespace Kernel

variable {R : Reader}

/-! ## The composition -/

/-- The pieces give what part L8 owes of the executions in which no overlap
site's permission is taken: the symbolic code's points are ordered, it describes them, and no strand
of theirs is stuck for a reason of an operation's. Proved in
`DescribeProof/Compose.lean`. -/
def PiecesDescribe : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → RowTakesActs → ObjectStatesKept → ClauseReadsAvailable →
    AcceptedOperationsDefined → EntriesAndReturns → JoinsAndHeaders → OthersAndAtomic →
    StartedCallsPrecede → HeaderPartsFollow → SiteStepsTaken → LaunchNamesKept → RunLaunchesTaken → LoopStepsTaken →
    MemberInnerSteps →
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received →
      SymCode.Ordered (R.symbolic src) ∧ DescribedInOrder (R := R) src env start received

end Kernel
