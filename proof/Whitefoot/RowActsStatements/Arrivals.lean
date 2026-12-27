import Whitefoot.RowActsStatements.Forms

namespace Kernel

/-- `FormsTake.arrives` alone: an arrival after a point that makes no call is
reached from a run there, at the reading of the machine that ran the row
(`Reader.Begins`). -/
def ArrivalsReached (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → R.InSource src f.point → Reader.Arrives (m :: prior) s f →
    ∀ p, R.lastPoint src prior s f = some p → p.returnsMember = false → ¬ PassesCall (R.symbolic src) (SPt.of p) →
      R.ReachedFrom src m prior s f (SPt.of p)

/-- From the step that executed a row to the strand's next arrival, the
releases it owes, its wait and the steps of other sources leave what its edge's
acts left, wherever the state at the next point reads; and the way to that point
passes the joins, headers and invariant statements between, its arrivals agreeing
with the moment (`Moment`). -/
def EdgesReachArrivals : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsKnown → ReferentsLedAlike → EveryDescribed WritesTake → ExpressionsTakeActs → OthersAndAtomic → FormsReachEdges →
      EveryDescribed ArrivalsReached

end Kernel
