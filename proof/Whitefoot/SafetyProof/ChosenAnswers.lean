module

public import Whitefoot.SafetyProof.CaptureTurns
public import Whitefoot.StateProof.Header.CutVisits

/-! # The answers of a turn from the visits before it

At a turn the choices of the earlier turns are made. The state's valuation is
the one that followed them through the headers, so the answers of the turn are
derived without an answer of the same turn. -/

@[expose] public section


namespace Kernel.JointInduction

open PrefixInduction ReadyArrivalsProof CallProof CaptureArrival HeaderPaths StateProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R}
  {atNode : Nat → Nat → Option (State (R.setting src))} {heads : Nat → Nat → Option String}
  {sites : ArrivalValues.ReaderSites R src w.nodeOf.node atNode heads}
  {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n N : Nat} {b : Body R.BodyTy}
  {reads : Nat → ActId → List (Nat × Nat)}
  {tracks : Nat → ActId → Holder R.BodyTy → Loc R.BodyTy → Prop} {vs : Nat → ActId → Valuation}

/-- What the program's reading and the arrivals say of the activation of one
running frame, up to the node `(i, j)` where its row asks. The operand reads
are those of the frame's own row. No answer is part of it. -/
structure FrameWalk (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    {atNode : Nat → Nat → Option (State (R.setting src))}
    (sites : ArrivalValues.ReaderSites R src w.nodeOf.node atNode heads)
    (ms : Nat → Machine SourcePt) (ss : Nat → StepSource) (n : Nat) (vs : Nat → ActId → Valuation)
    (s : StrandId) (f : Frame SourcePt) (i j : Nat) (point : w.nodeOf.node f.point = some (i, j)) where
  first : Nat
  before : first ≤ n
  points : Nat → VisitPoint (R.setting src) R.BodyTy
  walk : ActivationReads (w.realized src env start received) ms ss vs (heads i) points f.act first n
  state : R.stateAt src (SPt.of f.point) = some (points n).state
  arrival : (points n).arrival = R.reading src (ms n) (prior ms n) s f
  inputs : SValuation → Prop
  acts : List (Act (R.setting src))
  standing : R.Standing src (ms n) (prior ms n) s f.readAct (SPt.of f.point) (points n).arrival inputs
  transfer : (SPt.of f.point, some (points n).state, acts) ∈ (R.symbolic src).transfers (R.derives src)
  admits : ∀ u, (points n).admits u → inputs u ∧ CoversUnder (R.setting src) (points n).state (points n).arrival u
  wf : (points n).state.WellFormed = true
  constants : ∀ x, ((R.setting src).constant x).isSome = true →
    ((points n).arrival.store.get? ⟨.constant x, []⟩).isSome = true
  folds : ConstantsInStore (R.setting src).toRelSetting ((points n).arrival.frameOf (points n).state)
  rows : ∀ b h, ArrivalValues.RowReads ((sites.questions f.point i j (points n).state point state).sites b h)
    (points n).arrival f.act (vs n f.act)
  asked : ∀ u, (points n).admits u → Asked (R.cells src) (R.bodies src) heads (R.answers src) i j (points n).state
    (points n).arrival u f.act (vs n f.act) (points n).known (points n).saved
    (points n).visited

/-- The premises of one turn that are not about a header: the calls' separation,
the laws of the reading, and row inputs that may depend on the answers. The
frames at points with a state bring the walks of their activations. -/
structure WalkReads (w : Witness R) (B : ReaderCalls w src start received)
    (sites : ArrivalValues.ReaderSites R src w.nodeOf.node atNode heads) (env : Env)
    (ms : Nat → Machine SourcePt) (ss : Nat → StepSource) (n : Nat) (vs : Nat → ActId → Valuation) : Prop where
  separated : B.Separated env (ms n) (prior ms n)
  laws : StateLaws (R.setting src)
  counts : ∀ z : Int, inRange 64 false z = true →
    (R.setting src).typed (.int 64 false z) ((R.setting src).int 64 false) = true
  sound : DerivesSound (R.setting src) (R.derives src)
  select : SelectsReferences R src env start (ms n) (prior ms n)
  frames : NoneTaken (ms n) → ∀ s y f i j, RunningFrame (R.started src start received) env (ms n) s y f →
    ∀ point : w.nodeOf.node f.point = some (i, j), (R.stateAt src (SPt.of f.point)).isSome = true →
      Nonempty (FrameWalk w src env start received sites ms ss n vs s f i j point)
  rows : ProvesHoldsAt (R.started src start received) env (R.cells src) (R.answers src) w.nodeOf.node
    w.ownVal (ms n) → RowInputs (w.realized src env start received) (ms n)

/-- Values below `2 ^ 64` are the integers of an index. -/
theorem fits_index {σ : StateSetting} (laws : StateLaws σ)
    (counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {k : Nat} (small : k < 2 ^ 64) : inTypeRange σ (.owned (.int 64 false (Int.ofNat k))) (σ.int 64 false) = true := by
  refine inTypeRange_of_typed laws (counts _ ?_)
  have bound : (k : Int) < (2 : Int) ^ 64 := by omega
  unfold inRange
  rw [ite_eq_right Bool.false_ne_true]
  exact decide_eq_true ⟨Int.natCast_nonneg k, bound⟩

/-- The walk of a frame's activation gives what its questions observe. The
valuation is chosen before any question of the frame. -/
theorem FrameWalk.observed {val : Machine SourcePt → Frame SourcePt → Valuation} {s : StrandId}
    {f : Frame SourcePt} {i j : Nat} {point : w.nodeOf.node f.point = some (i, j)}
    (h : FrameWalk w src env start received sites ms ss n vs s f i j point)
    (cut : Cut (w.realized src env start received) ms ss b reads n tracks vs) (held : Assigns val ms vs n)
    (own : f.readAct = f.act)
    (laws : StateLaws (R.setting src))
    (counts : ∀ z : Int, inRange 64 false z = true →
      (R.setting src).typed (.int 64 false z) ((R.setting src).int 64 false) = true)
    (select : SelectsReferences R src env start (ms n) (prior ms n))
    (small : ∀ i ≤ n, ∀ a, ∀ p ∈ reads i a, p.2 < 2 ^ 64) :
    ArrivalValues.Observed sites (ms n) (prior ms n) val s f i j point := by
  have values : val (ms n) f = vs n f.act :=
    (congrFun (held n (Nat.le_refl n)) f).trans (congrArg (vs n) own)
  have fits : ∀ k ≤ n, ∀ x, inTypeRange (R.setting src)
      (.owned (.int 64 false (Int.ofNat (vs k f.act x)))) ((R.setting src).int 64 false) = true :=
    fun k le x => fits_index laws counts (cut.small (small := (· < 2 ^ 64)) (Nat.two_pow_pos 64) small k le f.act x)
  obtain ⟨u, ok, carried⟩ := h.walk.holds h.before cut fits n h.before (Nat.le_refl n)
  obtain ⟨given, cover⟩ := h.admits u ok
  have standing := h.standing
  have rows := h.rows
  have constants := h.constants
  have folds := h.folds
  have asked := h.asked u ok
  rw [h.arrival] at standing cover rows constants folds asked
  have selecting := ArrivalValues.selectingAt select standing h.transfer h.state given cover
  have pt : ArrivalValues.AtPoint (h.points n).state (R.reading src (ms n) (prior ms n) s f) u :=
    ⟨laws, counts, h.wf, cover, constants, folds, selecting⟩
  refine ⟨_, h.state, h.inputs, h.acts, u, standing, h.transfer, given, cover, h.wf, constants, folds, ?_, ?_⟩
  · rw [values]
    exact rows
  · rw [values]
    refine carried.inputs pt (fun c body => ?_) asked
    exact (rows c body).formation

/-- The walks of the frames that run at a turn give the readings of that turn. -/
theorem WalkReads.turnReads {B : ReaderCalls w src start received} (h : WalkReads w B sites env ms ss n vs)
    (cut : Cut (w.realized src env start received) ms ss b reads n tracks vs) (held : Assigns w.ownVal ms vs n)
    (free : (w.realized src env start received).MemberFree)
    (small : ∀ i ≤ n, ∀ a, ∀ p ∈ reads i a, p.2 < 2 ^ 64) : TurnReads B sites env ms n where
  separated := h.separated
  reads := ⟨h.laws, h.counts, h.sound, h.select, fun ordered s y f i j run point present => by
    obtain ⟨walk⟩ := h.frames ordered s y f i j run point present
    obtain ⟨reach, _, found, _, _, rest, stack⟩ := run
    exact walk.observed cut held (free.acts _ reach y (List.mem_of_find?_eq_some found) f
      (by rw [stack]; exact List.mem_cons_self)) h.laws h.counts h.select small⟩
  rows := h.rows

/-- The premises of one prefix of a source program, turn by turn: the static and
storage facts, and at each turn the walks of its running frames under the
choices made so far. No turn is given an answer or an input of its own. -/
structure WalkPrefix (env : Env) (sites : ArrivalValues.ReaderSites R src w.nodeOf.node atNode heads)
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
  indices : ∀ i ≤ N, ∀ a, ∀ p ∈ reads i a, p.2 < 2 ^ 64
  turns : ∀ i < N, ∀ tracks vs, Cut (w.realized src env start received) ms ss b reads i tracks vs →
    ∀ val, Assigns val ms vs i → ((w.withValues val).realized src env start received).InputsOn ms ss i →
    WalkReads (w.withValues val) (B val) sites env ms ss i vs

variable {B : ∀ val, ReaderCalls (w.withValues val) src start received}

/-- The state side and the ownership side are proved for one prefix by one
induction: each turn's walks give its answers, and its answers give its choice. -/
theorem WalkPrefix.readPrefix (h : WalkPrefix env sites B ms ss N b reads) :
    ReadPrefix env sites B ms ss N b reads where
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
    (h.turns i lt tracks vs cut val held own).turnReads (w := w.withValues val)
      (cut.withVal val) held own.free fun j le => h.indices j (Nat.le_trans le (Nat.le_of_lt lt))

#print axioms FrameWalk.observed
#print axioms WalkPrefix.readPrefix

end Kernel.JointInduction
