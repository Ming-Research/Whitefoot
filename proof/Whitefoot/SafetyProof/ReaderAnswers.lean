import Whitefoot.SafetyProof.JointInduction
import Whitefoot.SafetyProof.EdgeFacts
import Whitefoot.SafetyProof.CallPrefix
import Whitefoot.QuerySites

/-! # One input valuation for the two branches of an ownership answer

The activation identifies the formal parameters. The strand which is
running the frame identifies the arrival record. Keep both when projecting
a path, even where the node has no affirmative answers.
-/

namespace Kernel.JointInduction
open StateProof DescribeProof ArrivalValues PrefixInduction

abbrev SourceStage := Machine SourcePt → List (Machine SourcePt) → Prop

def readerParts (R : Reader) (src : SourceProgram) (track : ActId → FormalTracking)
    (frames separate incoming answers outgoing : SourceStage) : Parts SourcePt (R.setting src) where
  code := R.symbolic src
  derive := R.derives src
  row s d := (track (s, d)).row
  act s d := (s, d)
  alive s d a := (track (s, d)).live a
  stands m xs s d p a inputs := ∃ strand, R.Walked src strand (s, d) (m :: xs) p a inputs
  frames := frames
  separate := separate
  incoming := incoming
  answers := answers
  outgoing := outgoing

variable {R : Reader} {src : SourceProgram} {track : ActId → FormalTracking}
  {frames separate incoming answers outgoing : SourceStage}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {xs : List (Machine SourcePt)}

theorem readerPath (rules : MeasureRules R src)
    (ex : Execution (R.started src start received) env (m :: xs)) (none_ : NoneTaken m)
    (past : Before (R.started src start received) env
      (Histories (R.started src start received) env (EdgeFacts R src track)) m)
    (now : EdgeFacts R src track m xs) {s : StrandId} {d : Nat} {p : SPt} {a : ArrivalAt (R.setting src)}
    {inputs : SValuation → Prop}
    (here : (readerParts R src track frames separate incoming answers outgoing).stands m xs s d p a inputs) :
    ∃ inside, StatePath (R.symbolic src) (R.derives src) (track (s, d)).row (s, d)
      ((track (s, d)).live a) inside p a inputs := by
  obtain ⟨_, walk⟩ := here
  exact EdgeFacts.path rules ex none_ past now walk

theorem measuredFrame
    (arrived : (readerParts R src track frames separate incoming answers outgoing).Arrived m xs)
    (described : R.Described src env start (m :: xs)) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready m s f) (source : R.InSource src f.point) :
    ∃ st u inputs, R.stateAt src (SPt.of f.point) = some st ∧
      R.Walked src s f.readAct (m :: xs) (SPt.of f.point) (R.reading src m xs s f) inputs ∧
      Measured st (R.reading src m xs s f) inputs u := by
  obtain ⟨inputs, walk, _⟩ := described.1 s f ready source
  obtain ⟨_, st, u, _, record⟩ := arrived f.readAct.1 f.readAct.2 (SPt.of f.point)
    (R.reading src m xs s f) inputs ⟨s, walk⟩
  exact ⟨st, u, inputs, record.lookup, walk, record.measured⟩

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {prog : OwnProgram T}
  {pr : Nat → Nat → Query T → Bool} {heads : Nat → Nat → Option String}
  {node : SourcePt → Option (Nat × Nat)} {atNode : Nat → Nat → Option (State (R.setting src))}
  {val : Machine SourcePt → Frame SourcePt → Valuation}

/-- Even at an unqueried node, the record, state and typed valuation all
belong to the actual supplied history. -/
theorem alignedFrame
    (ex : Execution (R.started src start received) env (m :: xs))
    (arrived : (readerParts R src track frames separate incoming answers outgoing).Arrived m xs)
    (described : R.Described src env start (m :: xs))
    {s : StrandId} {y : Strand SourcePt} {f : Frame SourcePt} {i j : Nat}
    (run : RunningFrame (R.started src start received) env m s y f)
    (point : node f.point = some (i, j)) (source : R.InSource src f.point)
    (same : atNode i j = R.stateAt src (SPt.of f.point)) :
    ∃ st u inputs, (reading R src).aligned node atNode m s f xs = some (i, j, st, R.reading src m xs s f) ∧
      R.Walked src s f.readAct (m :: xs) (SPt.of f.point) (R.reading src m xs s f) inputs ∧
      Measured st (R.reading src m xs s f) inputs u := by
  obtain ⟨st, u, inputs, lookup, walk, measured⟩ :=
    measuredFrame arrived described (ClauseReads.ready_of_running run) source
  exact ⟨st, u, inputs, alignedAt ex run point same lookup, walk, measured⟩

/-- Evidence about operands at a single node. Neither branch takes the
truth of a query or the result of deriving an obligation as input. -/
def ReadsAt (tc : TypeCells T) (prog : OwnProgram T) (pr : Nat → Nat → Query T → Bool)
    (heads : Nat → Nat → Option String) {σ : StateSetting} (st : State σ) (a : ArrivalAt σ)
    (u : SValuation) (f : Frame SourcePt) (i j : Nat) (v : Valuation) : Prop :=
  ClauseReads.Selecting st a u ∧
  (∃ questions : Questions tc prog pr i j st, ∀ b h, RowReads (questions.sites b h) a f.act v) ∧
  ArrivalValues.HeaderInputs tc prog heads pr i j st a u f.act v

theorem readerAnswers (rules : MeasureRules R src) (sound : DerivesSound (R.setting src) (R.derives src))
    (ex : Execution (R.started src start received) env (m :: xs))
    (arrived : (readerParts R src track frames separate incoming answers outgoing).Arrived m xs)
    (described : R.Described src env start (m :: xs))
    (same : ∀ p i j, node p = some (i, j) → atNode i j = R.stateAt src (SPt.of p))
    (source : ∀ p i j, node p = some (i, j) → R.InSource src p)
    (origin : ∀ i j (q : Query T), q.isApart = false → pr i j q = true →
      prOfStates (R.derives src) heads prog atNode i j q = true)
    (counts : ∀ z : Int, inRange 64 false z = true →
      (R.setting src).typed (.int 64 false z) ((R.setting src).int 64 false) = true)
    (constants : ∀ x, ((R.setting src).constant x).isSome = true →
      (m.store.get? ⟨.constant x, []⟩).isSome = true)
    (reads : ∀ s y f i j, RunningFrame (R.started src start received) env m s y f →
      node f.point = some (i, j) → ∀ st u inputs, R.stateAt src (SPt.of f.point) = some st →
      R.Walked src s f.readAct (m :: xs) (SPt.of f.point) (R.reading src m xs s f) inputs →
      Measured st (R.reading src m xs s f) inputs u →
      ReadsAt tc prog pr heads st (R.reading src m xs s f) u f i j (val m f)) :
    StateAnswersAt (R.started src start received) env tc pr node val m := by
  apply ArrivalValues.answersAt (reading R src) xs origin
  intro s y f i j run point
  obtain ⟨st, u, inputs, aligned, walk, measured⟩ :=
    alignedFrame ex arrived described run point (source _ _ _ point) (same _ _ _ point)
  have lookup := (same _ _ _ point).symm.trans (alignedState point aligned)
  obtain ⟨selects, ⟨questions, rows⟩, header⟩ := reads s y f i j run point st u inputs lookup walk measured
  have pt : AtPoint st (R.reading src m xs s f) u :=
    ⟨rules.laws, counts, measured.wf.wellFormed, measured.covered, constants,
      constantsInStore_stores measured.stores rfl rfl, selects⟩
  exact ⟨st, _, u, aligned, measured.covered, lawsAt rfl pt sound questions rows header⟩

end Kernel.JointInduction
