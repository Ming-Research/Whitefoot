import Whitefoot.DescribeProof.MeasuredOccurrences
import Whitefoot.DescribeProof.TransferShapes
import Whitefoot.SafetyProof.Composition
import Whitefoot.SafetyProof.ReaderBounds
import Whitefoot.SafetyProof.ReaderConclusions
import Whitefoot.StateProof.Join

/-! # Inputs and uses of measured occurrences, without generic run coverage -/

namespace MeasuredOccurrencesFixture
open Kernel Kernel.DescribeProof Kernel.StateProof

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed} {env : Env}

/-- The lookup callback of entersAndReturns needs formation only. -/
example (rules : MeasureRules R src) (p : SPt) (a : ArrivalAt (R.setting src)) (inputs : SValuation → Prop)
    (run : R.Run src p a inputs) : ∃ st, R.stateAt src p = some st := by
  obtain ⟨st, lookup, _⟩ := (acceptedTransfersFormed R src rules.accepts rules.reads rules.laws).state p a inputs run
  exact ⟨st, lookup⟩

/-- The third alternative of arriving_back is available before the join
when its actual predecessor was measured. -/
example (rules : MeasureRules R src) {p q fork : SPt} {st : State (R.setting src)}
    {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop} {v : SValuation}
    {acts : List (Act (R.setting src))} {j : String} {inputs : List (SPt × List (Act (R.setting src)))}
    (edge : SymCode.into (R.symbolic src) q = .join j fork inputs) (mem : (p, acts) ∈ inputs)
    (lookup : R.stateAt src p = some st) (before : Measured st a prior v)
    (taken : ActsTaken (R.setting src) st acts a b prior out) :
    basisContradictory (R.setting src) (st.applyAll acts) = false := by
  have ok := (acceptedTransfersFormed R src rules.accepts rules.reads rules.laws).join _ _ _ _ _ _ _ edge mem lookup
  have shape := source_transfer_shape R src rules.reads q
  rw [edge] at shape
  obtain ⟨_, post, _⟩ := before.afterActs rules.laws rules.cells taken ok.1 (shape (p, acts) mem)
  exact JoinCovered.basis_kept rules.laws post.wf.wellFormed post.covered post.stores

example {x : MeasureHistory R src} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {f : Frame SourcePt} {row alive inputs} (steps : MeasureSteps x row alive) (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src)) (turns : x.turns = m :: prior) (act : x.act = f.readAct)
    (calls : ∀ n ∈ m :: prior, n.CallsOnly (R.code src))
    (walk : R.Walked src x.strand x.act x.turns (SPt.of f.point) (R.reading src m prior x.strand f) inputs) :
    MeasuredAt R src (Machine.asStatements (R.code src) m)
      (prior.map (Machine.asStatements (R.code src))) x.strand f := by
  obtain ⟨_, _, run⟩ := steps.measured rules sound walk
  exact measuredAt_calls turns act calls run

variable {m : Machine SourcePt} {prior : List (Machine SourcePt)}

example (ex : Execution (R.started src start received) env (m :: prior))
    (evidence : MeasuredOccurrences R src (m :: prior) (Machine.asStatements (R.code src))) :
    ∀ x ∈ arrivalsOf (R.setting src) (R.history src) (R.symbolic src).joinOf (R.symbolic src).preds
        (R.symbolic src).opens referentBinding (fromStart ((m :: prior).map (Machine.asStatements (R.code src)))),
      R.InSource src x.1 → ∃ st, R.stateAt src (SPt.of x.1) = some st ∧ Covers (R.setting src) st x.2 :=
  arrivalsAsStatements ex (measured_coverage ex (Machine.asStatements_ids _) evidence)

example (ex : Execution (R.started src start received) env (m :: prior)) (none_ : NoneTaken m)
    (evidence : MeasuredOccurrences R src (m :: prior) (Machine.asStatements (R.code src)))
    (free : RaceFreeRuns (R.started src start received) env) (order : DescribedInOrder (R := R) src env start received) :
    ∀ s why, RunsSource (R := R) src m s →
      stepStrand (R.started src start received) env m s = .stop (.stuck why) → stuckOwner why ≠ some .operations :=
  order.stops free m prior ex none_ (measured_coverage ex (Machine.asStatements_ids _) evidence)

section Reader
open Kernel.JointInduction Kernel.JointInduction.ReaderCalls

/-- The parts the Reader installs give the bounds as well as coverage. Its
local steps are an input here and may rest on further premises. -/
example {w : Witness R} {B : ReaderCalls w src start received} {track : ActId → FormalTracking} {more : SourceStage}
    (localSteps : JointSteps (B.parts track env more) (R.started src start received) env)
    (rules : MeasureRules R src) (sound : DerivesSound (R.setting src) (R.derives src))
    (ex : Execution (R.started src start received) env (m :: prior)) (none_ : NoneTaken m) :
    OccurrenceBounds R src (m :: prior) (Machine.asStatements (R.code src)) :=
  readerBounds (track := track) (frames := (B.parts track env more).frames)
    (separate := B.Separated env) (incoming := Incoming R src env start track)
    (answers := B.Answered env) (outgoing := (B.parts track env more).outgoing)
    localSteps (rules.code sound) (fun _ _ h => asSource_callsOrLaunch h.plain h.described) ex none_

end Reader

end MeasuredOccurrencesFixture
