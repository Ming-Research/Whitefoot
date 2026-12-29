import Whitefoot.SafetyProof.ReaderCalls
import Whitefoot.QueryAnswers

/-! # Composing the local steps for a Reader execution -/

namespace Kernel.JointInduction.ReaderCalls
open PrefixInduction ReadyArrivalsProof StateProof DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}
  (B : ReaderCalls w src start received) (track : ActId → FormalTracking)

/-- The description and measured edges are separate inputs to the next
stages. The latter are indexed by the view of each individual machine. -/
structure Incoming (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (track : ActId → FormalTracking) (m : Machine SourcePt) (xs : List (Machine SourcePt)) : Prop where
  described : R.Described src env start (m :: xs)
  plain : ∀ u ∈ m :: xs, u.CallsOnly (R.code src)
  edges : ViewedEdges R src track (Machine.asStatements (R.code src)) m xs

def parts (env : Env) (more : SourceStage) : Parts SourcePt (R.setting src) :=
  readerParts R src track (FramesOn (w.realized src env start received)) (B.Separated env)
    (Incoming R src env start track) (B.Answered env)
    (fun m xs => (w.realized src env start received).RealizesAt m ∧
      (w.realized src env start received).SourceFacts m ∧ more m xs)

variable {more : SourceStage}

/-- Static sites and the observations of an individual measured node.
The transfer and the reference selection precede all key extensions. -/
structure OperandReads (w : Witness R) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) where
  atNode : Nat → Nat → Option (State (R.setting src))
  heads : Nat → Nat → Option String
  sites : ArrivalValues.ReaderSites R src w.nodeOf.node atNode heads
  source : ∀ p i j, w.nodeOf.node p = some (i, j) → R.InSource src p
  counts : ∀ z : Int, inRange 64 false z = true →
    (R.setting src).typed (.int 64 false z) ((R.setting src).int 64 false) = true
  constants : ∀ m xs, Execution (R.started src start received) env (m :: xs) →
    ∀ x, ((R.setting src).constant x).isSome = true →
      (m.store.get? ⟨.constant x, []⟩).isSome = true
  select : ∀ m xs, Execution (R.started src start received) env (m :: xs) →
    NoneTaken m → SelectsReferences R src env start m xs
  observe : ∀ m xs, Execution (R.started src start received) env (m :: xs) → NoneTaken m →
    ∀ s y f i j, RunningFrame (R.started src start received) env m s y f →
    ∀ point : w.nodeOf.node f.point = some (i, j), ∀ st u inputs,
    ∀ lookup : R.stateAt src (SPt.of f.point) = some st,
    R.Walked src s f.readAct (m :: xs) (SPt.of f.point) (R.reading src m xs s f) inputs →
    Measured st (R.reading src m xs s f) inputs u →
    (∃ acts, (SPt.of f.point, some st, acts) ∈ (R.symbolic src).transfers (R.derives src)) ∧
    (∀ b h, ArrivalValues.RowReads ((sites.questions f.point i j st point lookup).sites b h)
      (R.reading src m xs s f) f.act (w.ownVal m f)) ∧
    ArrivalValues.HeaderInputs (R.cells src) (R.bodies src) heads (R.answers src) i j st
      (R.reading src m xs s f) u f.act (w.ownVal m f)

theorem steps (h : StaticPremises w permits src env start received)
    (plain : ∀ u, PlainPoints.LaunchFreeAt (R.started src start received) env u)
    (ranges : RangesCounted (R.started src start received) env)
    (frames : FrameRules (w.realized src env start received))
    (sites : SiteInputs (R.started src start received) env (R.judges src) (w.launchReading src))
    (inputs : B.Inputs permits env) (rules : MeasureRules R src)
    (counts : ∀ u ys, Execution (R.started src start received) env (u :: ys) →
      (B.parts track env more).outgoing u ys → CountSource (w.realized src env start received) u)
    (carries : ∀ u ys source v, Execution (R.started src start received) env (u :: ys) →
      (B.parts track env more).outgoing u ys →
      stepAt (R.started src start received) env u source = some v → NoneTaken v →
      (w.realized src env start received).Carries u source v)
    (incoming : ∀ m xs, Execution (R.started src start received) env (m :: xs) → NoneTaken m →
      Past (B.parts track env more) (R.started src start received) env m →
      FramesOn (w.realized src env start received) m xs → HandlesCountedIn m →
      ¬ Race m.trace → HandlesInOrder m → B.Separated env m xs → Incoming R src env start track m xs)
    (reads : OperandReads w src env start received)
    (outgoing : ∀ m xs, Execution (R.started src start received) env (m :: xs) → NoneTaken m →
      Past (B.parts track env more) (R.started src start received) env m →
      FramesOn (w.realized src env start received) m xs → HandlesCountedIn m →
      ¬ Race m.trace → HandlesInOrder m → B.Separated env m xs → Incoming R src env start track m xs →
      (B.parts track env more).Arrived m xs → B.Answered env m xs →
      (w.realized src env start received).RealizesAt m ∧
      (w.realized src env start received).facts m ∧
      more m xs) :
    JointSteps (B.parts track env more) (R.started src start received) env where
  frames _ _ _ none_ past :=
    framesFromPast (D := B.parts track env more) frames (fun _ _ x => x)
      (fun _ _ x => ⟨x.1, x.2.1⟩) counts carries none_ past
  counted _ _ ex _ _ land := FramesOn.counted (Q := w.realized src env start received) land ex
  race _ _ _ _ ex edge none_ past _ _ :=
    ⟨_, _, _, _, readerRace sites (fun u _ _ _ => plain u) ex edge none_ past⟩
  separate _ _ _ none_ past land count free order :=
    B.separate (D := B.parts track env more) h plain ranges inputs (fun _ _ x => x)
      none_ past land count free order
  incoming := incoming
  path := by
    intro m xs ex none_ past _ _ _ _ _ now s d p a prior here
    refine readerPath (track := track) (frames := (B.parts track env more).frames)
      (separate := B.Separated env) (incoming := Incoming R src env start track)
      (answers := B.Answered env) (outgoing := (B.parts track env more).outgoing)
      rules ex none_ ?_ now.edges (s := s) (d := d) here
    intro u v source reach taken rest ys run
    exact (past u v source reach taken rest ys run).incoming.edges
  answers := by
    intro m xs ex none_ _ _ _ _ _ sep now arrived
    apply B.finish sep
    refine readerAnswers (track := track) (frames := (B.parts track env more).frames)
      (separate := B.Separated env) (incoming := Incoming R src env start track)
      (answers := B.Answered env) (outgoing := (B.parts track env more).outgoing)
      rules h.sound ex arrived now.described now.plain reads.sites.same reads.source
      reads.sites.origin reads.counts (reads.constants m xs ex) ?_
    intro s y f i j run point st u inputs lookup walk measured
    obtain ⟨⟨_, transfer⟩, rows, header⟩ :=
      reads.observe m xs ex none_ s y f i j run point st u inputs lookup walk measured
    exact ⟨ArrivalValues.selectingAt (reads.select m xs ex none_) walk.stands.standing transfer
      lookup measured.input measured.covered, ⟨reads.sites.questions _ _ _ _ point lookup, rows⟩, header⟩
  outgoing := by
    intro m xs ex none_ past land count free order sep now arrived answers
    obtain ⟨row, facts, extra⟩ := outgoing m xs ex none_ past land count free order sep now arrived answers
    obtain ⟨ms, run, last, hist⟩ := indexed ex
    obtain ⟨ss, path⟩ := SelectedPrefix.select run
    letI := R.bodyTypes src
    have holds := (answers ms ss _ path last hist).proves
    rw [last] at holds
    exact ⟨row, ⟨facts, holds⟩, extra⟩

#print axioms steps

end Kernel.JointInduction.ReaderCalls
