import Whitefoot.SafetyProof.ReaderConclusions

/-! # Applying the Reader projections at one selected prefix -/

namespace Kernel.ReaderJoint
open JointInduction JointInduction.ReaderCalls PrefixInduction ReadyArrivalsProof StateProof DescribeProof CallProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {track : ActId → FormalTracking} {more : SourceStage}

/-- Supply the local providers directly. The consumer has no joint
invariant, completed description or safety theorem as an input. -/
theorem projections (B : ReaderCalls w src start received)
    (h : StaticPremises w permits src env start received)
    (never : LaunchesNone (R.started src start received) env)
    (ranges : RangesCounted (R.started src start received) env)
    (unread : FrozenUnread (P := SourcePt) (R.started src start received) env)
    (frames : FrameRules (w.realized src env start received))
    (sites : SiteInputs (R.started src start received) env (R.judges src) (w.launchReading src))
    (inputs : B.Inputs permits env) (rules : MeasureRules R src)
    (carries : ∀ u ys source v, Execution (R.started src start received) env (u :: ys) →
      (B.parts track env more).outgoing u ys →
      stepAt (R.started src start received) env u source = some v → NoneTaken v →
      CaptureEdge (w.realized src env start received) u source v)
    (covered : StepStaysCovered) (arrival : ArrivalRules B permits env track)
    (reads : OperandReads w src env start received)
    (outgoing : ∀ m xs, Execution (R.started src start received) env (m :: xs) → NoneTaken m →
      Past (B.parts track env more) (R.started src start received) env m →
      FramesOn (w.realized src env start received) m xs → HandlesCountedIn m →
      ¬ Race m.trace → HandlesInOrder m → B.Separated env m xs → Incoming R src env start track m xs →
      (B.parts track env more).Arrived m xs → B.Answered env m xs →
      RowInputs (w.realized src env start received) m ∧
      RowResults R src env start m xs ∧ more m xs)
    (entry : ∀ a, PointReading.act (Code.entry (P := SourcePt) (R.started src start received)) a = a)
    {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (path : SelectedPrefix (R.started src start received) env ms ss n) :
    letI := R.bodyTypes src
    let c := R.started src start received
    R.FactsHoldAt src env start ∧
    RealizesOn (UpTo c env (ms n)) (Crossed c env (ms n)) c env (R.cells src) (R.answers src)
      (R.bodies src) w.nodeOf w.ownVal ∧
    SeparatedAt (R.functions src) c (w.realization src) (R.judges src) B.reading env B.entry ms n ∧
    ProvesHoldsAt c env (R.cells src) (R.answers src) w.nodeOf.node w.ownVal (ms n) ∧
    CallsJudgedTrulyAt c env (R.functions src) (w.realization src) (ms n) ∧
    LaunchesJudgedTrulyAt c env (R.functions src) (w.realization src) (R.judges src) B.reading (ms n) ∧
    ¬ Race (ms n).trace ∧ HandlesInOrder (ms n) := by
  letI := R.bodyTypes src
  have none_ := Realized.noneTaken_of_launchesNone never path.reaches
  have localSteps := B.steps track (more := more) h never ranges unread frames sites inputs rules carries
    covered arrival reads outgoing
  have atCall := ReaderCalls.calls localSteps rules h.sound path none_
  have atEnd := ReaderCalls.endpoint localSteps rules h.sound
    ((reaches_started (c := R.started src start received)).mp path.reaches) none_
  exact ⟨ReaderCalls.coverage localSteps rules h.sound,
    ReaderCalls.realizes localSteps rules h.sound frames.checks entry carries path.reaches none_,
    ReaderCalls.separation localSteps rules h.sound path none_,
    atEnd.1.answers, ReaderCalls.judgedAtReadAct localSteps rules h.sound path none_,
    atCall.launches, atEnd.2⟩

#print axioms projections

end Kernel.ReaderJoint
