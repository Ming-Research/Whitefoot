module

public import Whitefoot.OwnProofs.CaptureInduction
public import Whitefoot.SafetyProof.ReaderCalls
public import Whitefoot.QueryAnswers

/-! # The inputs of a turn from the state's readings at that turn

The choices up to a turn come first. The state answers there are derived from
readings under those choices, and the row inputs may use the answers. -/

@[expose] public section


namespace Kernel.JointInduction

open PrefixInduction ReadyArrivalsProof CallProof CaptureArrival

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R}
  {atNode : Nat → Nat → Option (State (R.setting src))} {heads : Nat → Nat → Option String}
  {sites : ArrivalValues.ReaderSites R src w.nodeOf.node atNode heads}
  {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n N : Nat}

/-- What is read at one turn under one assignment. The answers of the turn are
no part of it: the row inputs may depend on them. -/
structure TurnReads (B : ReaderCalls w src start received)
    (sites : ArrivalValues.ReaderSites R src w.nodeOf.node atNode heads) (env : Env)
    (ms : Nat → Machine SourcePt) (n : Nat) : Prop where
  separated : B.Separated env (ms n) (prior ms n)
  reads : ArrivalValues.PrefixReads sites env start received (ms n) (prior ms n) w.ownVal
  rows : ProvesHoldsAt (R.started src start received) env (R.cells src) (R.answers src) w.nodeOf.node
    w.ownVal (ms n) → RowInputs (w.realized src env start received) (ms n)

/-- The state's readings, the calls' separation and the row inputs give every
input of the turn. The ownership inputs are of earlier turns only. -/
theorem turnInputs {B : ReaderCalls w src start received} (own : (w.realized src env start received).InputsOn ms ss n)
    (now : TurnReads B sites env ms n) : (w.realized src env start received).TurnInputs (ms n) := by
  letI := R.bodyTypes src
  have none_ := own.free.noneTaken own.path.reaches
  have state := now.reads.answers (PrefixInduction.actual own.path.run) none_
  have holds := (B.finish now.separated state ms ss n own.path rfl rfl).proves
  have answers : ProvesHoldsAt (R.started src start received) env (R.cells src) (R.answers src) w.nodeOf.node
      w.ownVal (ms n) := by
    intro s st f fn j running point v keys q yes
    rw [own.free.own (Realized.run_running.mpr running)]
    exact holds s st f fn j running point v keys q yes
  have row := now.rows answers
  exact ⟨row.rows, row.walks, row.host, row.machine, answers, row.keeps, row.exits, row.bare, row.starts⟩

/-- The static and storage premises of one prefix of a source program, and its
readings at each turn under the choices made so far. -/
structure ReadPrefix (env : Env) (sites : ArrivalValues.ReaderSites R src w.nodeOf.node atNode heads)
    (B : ∀ val, ReaderCalls (w.withValues val) src start received)
    (ms : Nat → Machine SourcePt) (ss : Nat → StepSource) (N : Nat) (b : Body R.BodyTy)
    (reads : Nat → ActId → List (Nat × Nat)) : Prop where
  path : SelectedPrefix (R.started src start received) env ms ss N
  free : (w.realized src env start received).MemberFree
  checks : (w.realized src env start received).run.Static
  constants : constantsHeld (R.cells src) (R.bodies src) (Machine.start (R.started src start received)).store = true
  entries : ∀ i < N, (w.realized src env start received).run.EntryNodes (ms (i+1))
  body : (R.bodies src)[0]? = some b
  shape : ∀ (fn : Nat) (b : Body R.BodyTy), (R.bodies src)[fn]? = some b → CaptureFresh.sourceShape b = true
  ordinary : ∀ (fn : Nat) (b : Body R.BodyTy), (R.bodies src)[fn]? = some b →
    CaptureFresh.ordinaryTargets (R.cells src) ((w.realized src env start received).pr fn) b = true
  starts : ∀ entry fn b, w.nodeOf entry = some (fn, 0) → (R.bodies src)[fn]? = some b → 0 < b.nodes.length
  consistent : ∀ act i v z, (i, v) ∈ reads 0 act → (i, z) ∈ reads 0 act → v = z
  reading : ∀ i < N, (ms (i+1)).ended = none →
    NextReads (w.realized src env start received).run (ms (i+1)) (reads (i+1))
  arguments : ∀ i ≤ N, PlainArguments (ms i).store
  turns : ∀ i < N, ∀ tracks vs, Cut (w.realized src env start received) ms ss b reads i tracks vs →
    ∀ val, Assigns val ms vs i → ((w.withValues val).realized src env start received).InputsOn ms ss i →
    TurnReads (w := w.withValues val) (B val) sites env ms i

variable {B : ∀ val, ReaderCalls (w.withValues val) src start received} {b : Body R.BodyTy}
  {reads : Nat → ActId → List (Nat × Nat)}

/-- The readings of each turn meet the step premise of the prefix theorem. -/
theorem ReadPrefix.supply (h : ReadPrefix env sites B ms ss N b reads) :
    Supply (w.realized src env start received) ms ss N b reads where
  path := h.path
  free := h.free
  checks := h.checks
  constants := h.constants
  entries := h.entries
  body := h.body
  shape := h.shape
  ordinary := h.ordinary
  starts := h.starts
  consistent := h.consistent
  reading := h.reading
  arguments := h.arguments
  turns i lt tracks vs cut val held own :=
    turnInputs (w := w.withValues val) own (h.turns i lt tracks vs cut val held own)

/-- One assignment serves both views along the prefix. -/
theorem ReadPrefix.covered (h : ReadPrefix env sites B ms ss N b reads) :
    ∃ val tracks vs k, ((w.withValues val).realized src env start received).InputsOn ms ss N ∧
      Covered (w.realized src env start received) ms ss N b reads val tracks vs k := by
  obtain ⟨val, tracks, vs, k, result⟩ := h.supply.covered
  exact ⟨val, tracks, vs, k, result.inputs, result⟩

/-- The prefix with its one assignment, as the call induction reads it. The
program reading `static` is about source points and holds for any values. -/
theorem ReadPrefix.lands (h : ReadPrefix env sites B ms ss N b reads) {permits : HostPermits}
    (static : ∀ val, StaticPremises (w.withValues val) permits src env start received)
    (counted : ∀ i ≤ N, ∀ p x, (ms i).store.get? p = some x → x.counted)
    (ordinary : ∀ i ≤ N, ReferencesOrdinary (ms i).store) :
    ∃ val, LandsOn (w.withValues val) permits src env start received ms ss N ∧
      ∃ tracks vs k, Covered (w.realized src env start received) ms ss N b reads val tracks vs k := by
  obtain ⟨val, tracks, vs, k, inputs, result⟩ := h.covered
  exact ⟨val, { toStaticPremises := static val, inputs, counted, ordinary }, tracks, vs, k, result⟩

#print axioms turnInputs
#print axioms ReadPrefix.covered
#print axioms ReadPrefix.lands

end Kernel.JointInduction
