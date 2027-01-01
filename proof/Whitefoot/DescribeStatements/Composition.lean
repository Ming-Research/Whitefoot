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

/-- Each edge on the way to an arrival of the newest machine, from a walk that
ends where it begins, reaches an arrival that the state there covers
(`Reader.Seen`). The transfers alone take the edge (the run that keeps
nothing). `EdgeFacts.seen` proves it from what the single edges give. -/
def EdgesSeen (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ (s : StrandId) (f : Frame SourcePt), Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ (p q : SPt) (a b : ArrivalAt (R.setting src)) (before after : SValuation → Prop),
      R.Walked src s f.readAct (m :: prior) p a before → SymStep (R.symbolic src) (R.derives src) p a before q b after →
      R.OnTheWay src m prior s f p a before q b after →
      SymRun (R.setting src) (R.symbolic src) (R.derives src) (fun _ _ _ => True) q b after → R.Seen src q b after

/-- The pieces give what part L8 owes of the executions in which no overlap
site's permission is taken: the symbolic code's points are ordered, it describes them, and no strand
of theirs is stuck for a reason of an operation's. Proved in
`DescribeProof/Compose.lean`. -/
def PiecesDescribe : Prop :=
  EveryDescribed (fun R src _ _ m prior => EdgesSeen R src m prior) → StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → RowTakesActs → ObjectStatesKept → ClauseReadsAvailable →
    AcceptedOperationsDefined → EntriesAndReturns → JoinsAndHeaders → OthersAndAtomic →
    StartedCallsPrecede → HeaderPartsFollow → SiteStepsTaken → LaunchNamesKept → RunLaunchesTaken → LoopStepsTaken →
    MemberInnerSteps →
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received →
      SymCode.Ordered (R.symbolic src) ∧ DescribedInOrder (R := R) src env start received

end Kernel
