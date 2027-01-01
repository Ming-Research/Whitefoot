module

public import Whitefoot.RowActsStatements.Forms
public import Whitefoot.DescribeStatements.Headers
public import Whitefoot.DescribeStatements.StartedCalls

@[expose] public section


namespace Kernel

/-- `FormsTake.arrives` alone: an arrival after a point that makes no call is
reached from a run there, at the reading of the machine that ran the row or, of
an atomic statement, of the one that tested its guard (`Reader.Begins`). -/
def ArrivalsReached (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → R.InSource src f.point → Reader.Arrives (m :: prior) s f →
    ∀ p, R.lastPoint src prior s f = some p → p.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of p) →
      R.ReachedFrom src m prior s f (SPt.of p)

/-- From the step that executed a row to the strand's next arrival, the
releases it owes, its wait and the steps of other sources leave what its edge's
acts left, wherever the state at the next point reads; and the way to that point
passes the joins, headers and invariant statements between, its arrivals agreeing
with the moment (`Moment`). Over a loop's back edge the version of a referent
that the loop writes in part follows the store by `HeaderPartsFollow`. There too the
arguments of a call started before the loop stand for what they did, since the
start precedes the loop's entry (`StartedCallsPrecede`). -/
def EdgesReachArrivals : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsKnown → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      ExpressionsTakeActs → OthersAndAtomic → GuardedStatesTyped →
      StartedCallsPrecede → HeaderPartsFollow → FormsReachEdges → EveryDescribed ArrivalsReached

end Kernel
