module

public import Whitefoot.SafetyProof.ReaderSteps
public import Whitefoot.SafetyProof.Composition

/-! # Consequences of the joint Reader steps for the safety proof -/

@[expose] public section


namespace Kernel.JointInduction.ReaderCalls
open PrefixInduction ReadyArrivalsProof StateProof DescribeProof CallProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {B : ReaderCalls w src start received}
  {track : ActId → FormalTracking} {more : SourceStage}
  (localSteps : JointSteps (B.parts track env more) (R.started src start received) env)
  (rules : MeasureRules R src) (sound : DerivesSound (R.setting src) (R.derives src))

include localSteps rules sound

/-- The statement view may rename the machines. The suffix supplying
the valuation is always a suffix of the original execution. -/
theorem coverage : R.FactsHoldAt src env start := by
  intro ms ex order
  have run := (executionFrom_started (c := R.started src start received) ms).mp ex
  cases ms with
  | nil => exact (run : False).elim
  | cons m xs =>
    apply arrivalsAsStatements run
    intro x mem source
    obtain ⟨_, _, _, _, st, _, v, _, _, _, _, lookup, measured⟩ :=
      readerMeasuredPrefixes (track := track) (frames := (B.parts track env more).frames)
        (separate := B.Separated env) (incoming := Incoming R src env start track)
        (answers := B.Answered env) (outgoing := (B.parts track env more).outgoing)
        localSteps (rules.code sound) (fun _ _ h => asSource_callsOrLaunch h.plain h.described)
        run (order m List.mem_cons_self) x mem source
    exact ⟨st, lookup, v, measured.covered⟩

/-- Argument paths and row separation are already available before
the current answers are established. -/
theorem separation {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (path : SelectedPrefix (R.started src start received) env ms ss n)
    (none_ : NoneTaken (ms n)) :
    letI := R.bodyTypes src
    SeparatedAt (R.functions src) (R.started src start received) (w.realization src)
      (R.judges src) B.reading env B.entry ms n := by
  have here := joint localSteps (rules.code sound) (actual path.run) none_
  exact here.separate ms ss n path rfl rfl

/-- In particular the judgment, the path and the row's answer concern
the same call. A return continuation uses the selected prefix ending
at that continuation. -/
theorem calls {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (path : SelectedPrefix (R.started src start received) env ms ss n)
    (none_ : NoneTaken (ms n)) :
    letI := R.bodyTypes src
    CallsAt (R.functions src) (R.started src start received) (w.realization src)
      (R.judges src) B.reading env B.entry (R.cells src) (R.answers src) w.nodeOf.node w.ownVal ms n := by
  have here := joint localSteps (rules.code sound) (actual path.run) none_
  exact here.answers ms ss n path rfl rfl

/-- The call chapter reads in the frame's activation. The selected
landing supplies equality with the source reading for each running frame. -/
theorem judgedAtReadAct {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (path : SelectedPrefix (R.started src start received) env ms ss n)
    (none_ : NoneTaken (ms n)) :
    letI := R.bodyTypes src
    CallsJudgedTrulyAt (R.started src start received) env (R.functions src) (w.realization src) (ms n) := by
  letI := R.bodyTypes src
  have here := joint localSteps (rules.code sound) (actual path.run) none_
  have land := here.frames ms ss n path rfl rfl
  intro s st fr fn i f b site callee x y l r running
  rw [land.free.own (Realized.run_running.mpr running)]
  exact (here.answers ms ss n path rfl rfl).judged s st fr fn i f b site callee x y l r running

theorem endpoint {m : Machine SourcePt}
    (reach : Reaches (R.code src) env (R.startOf src start) m) (none_ : NoneTaken m) :
    (w.realized src env start received).TurnInputs m ∧ ¬ Race m.trace ∧ HandlesInOrder m := by
  obtain ⟨_, ex⟩ := execution_of_reaches ((reaches_started (c := R.started src start received)).mpr reach)
  have here := joint localSteps (rules.code sound) ex none_
  exact ⟨here.outgoing.1, here.free, here.order⟩

/-- Project row realization and capture preservation with the same
witness throughout. No step beyond the given endpoint is used. -/
theorem realizes {m : Machine SourcePt}
    (checks : (w.realized src env start received).run.Static)
    (entry : ∀ a, PointReading.act (Code.entry (P := SourcePt) (R.started src start received)) a = a)
    (carries : ∀ u ys source v, Execution (R.started src start received) env (u :: ys) →
      (B.parts track env more).outgoing u ys →
      stepAt (R.started src start received) env u source = some v → NoneTaken v →
      CaptureEdge (w.realized src env start received) u source v)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (none_ : NoneTaken m) :
    let c := R.started src start received
    RealizesOn (UpTo c env m) (Crossed c env m) c env (R.cells src) (R.answers src)
      (R.bodies src) w.nodeOf w.ownVal := by
  have turn : ∀ u, UpTo (R.started src start received) env m u →
      (w.realized src env start received).TurnInputs u := by
    intro u onPath
    have route : PassesThrough (R.started src start received) env m u := by
      rcases onPath with ⟨startU, v, source, taken, rest⟩ | ⟨_, rfl⟩
      · exact ⟨startU, .step _ _ _ source taken rest⟩
      · exact ⟨reach, .refl _⟩
    obtain ⟨_, ex⟩ := execution_of_reaches route.1
    exact (joint localSteps (rules.code sound) ex
      (fun x mem => none_ x (members_of_reaches route.1 route.2 mem))).outgoing.1
  refine ⟨checks.accepted, checks.formed, checks.apart, checks.calls, checks.tails, checks.cover,
    checks.writes, checks.refs, checks.names, ⟨checks.point, entry⟩, checks.arguments,
    fun u hu => (turn u hu).rows, ⟨fun u hu => (turn u hu).walks, fun u hu => (turn u hu).host⟩,
    ?_, checks.cells⟩
  · rintro u v source ⟨startU, taken, rest⟩
    obtain ⟨ys, ex⟩ := execution_of_reaches startU
    have earlier : NoneTaken u :=
      fun x mem => none_ x (members_of_reaches startU (.step u v m source taken rest) mem)
    exact carries u ys source v ex (joint localSteps (rules.code sound) ex earlier).outgoing taken
      (fun x mem => none_ x (members_of_reaches (startU.tail taken) rest mem))

#print axioms coverage
#print axioms separation
#print axioms calls
#print axioms judgedAtReadAct
#print axioms endpoint
#print axioms realizes

end Kernel.JointInduction.ReaderCalls
