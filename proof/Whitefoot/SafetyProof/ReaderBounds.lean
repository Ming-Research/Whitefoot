module

public import Whitefoot.SafetyProof.ReaderAnswers
public import Whitefoot.DescribeProof.MeasuredOccurrences

/-! # Join bounds and carried forms at the arrivals of the joint induction

The joint induction proves a measured valuation at each prefix on which no
member overlapped. Reading it at every ready occurrence gives the bounds the
joins recorded and the forms they carried, which coverage of the arrivals
alone leaves out. `StepStaysCovered` is no premise here. The supplier of
`JointSteps` may still take it. -/

@[expose] public section


namespace Kernel.JointInduction
open StateProof DescribeProof ArrivalValues PrefixInduction

variable {R : Reader} {src : SourceProgram} {track : ActId → FormalTracking}
  {frames separate incoming answers outgoing : SourceStage}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {xs : List (Machine SourcePt)}

theorem readerOccurrences
    (steps : JointSteps (readerParts R src track frames separate incoming answers outgoing)
      (R.started src start received) env)
    (rules : CodeRules (R.symbolic src) (R.derives src))
    (description : ∀ n ys, incoming n ys → R.DescribedAsSource src env start (n :: ys))
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m) :
    MeasuredOccurrences R src (m :: xs) (Machine.asStatements (R.code src)) := by
  intro _ n ys _ sub s f ready source
  have run := execution_suffix _ n ys ex sub
  have order := noneTaken_suffix xs m n ys ex none_ sub
  have here := joint steps rules run order
  obtain ⟨st, v, inputs, lookup, walk, measured⟩ :=
    measuredFrame here.arrived (description n ys here.incoming) ready source
  exact ⟨inputs, st, v, walk.traced, lookup, measured⟩

theorem readerBounds
    (steps : JointSteps (readerParts R src track frames separate incoming answers outgoing)
      (R.started src start received) env)
    (rules : CodeRules (R.symbolic src) (R.derives src))
    (description : ∀ n ys, incoming n ys → R.DescribedAsSource src env start (n :: ys))
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m) :
    OccurrenceBounds R src (m :: xs) (Machine.asStatements (R.code src)) :=
  measured_bounds ex (Machine.asStatements_ids _) (readerOccurrences steps rules description ex none_)

end Kernel.JointInduction
