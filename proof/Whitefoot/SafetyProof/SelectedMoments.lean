import Whitefoot.SafetyProof.SelectedLanding

/-! # The selected step out of the row preceding an arrival -/

namespace Kernel.LandsOn
open PrefixInduction DescribeProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
  {n : Nat} {s : StrandId} {f : Frame SourcePt}

/-- The frame reads its own activation on this suffix of the execution. -/
theorem readsAt (h : LandsOn w permits src env start received ms ss n)
    {m : Machine SourcePt} {xs : List (Machine SourcePt)} (sub : (m :: xs) <:+ ms n :: prior ms n)
    (ready : Ready m s f) : f.readAct = f.act := by
  obtain ⟨i, _, rfl, _, turn⟩ := h.suffix sub
  obtain ⟨_, st, found, _, _, _, callers, frames⟩ := ready
  exact plainPoints (c := R.started src start received) (sourceJudged h.accepts) h.contexts.sites
    (sitesFollow_of_formed h.contexts.sites) h.rows.texts h.rows.once turn.landed.arrived.path.reaches
    turn.launchFree st (List.mem_of_find?_eq_some found) f (by rw [frames]; exact List.mem_cons_self)

/-- Keep the actual choice of source and the transport over this edge,
including when the arrival is several turns after the row. -/
theorem leftOn (h : LandsOn w permits src env start received ms ss n)
    (ready : Ready (ms n) s f) (arrives : Reader.Arrives (ms n :: prior ms n) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src (prior ms n) s f.readAct made earlier g strand store events c) :
    ∃ i < n, made = ms i ∧ earlier = prior ms i ∧ ss i = .strand s ∧
      stepBy (R.started src start received) env made s = some (ms (i + 1)) ∧
      (w.realized src env start received).Carries made (.strand s) (ms (i + 1)) ∧
      g.act = f.readAct := by
  have path := h.landed.arrived.path
  have own := (h.readsAt (row.before.trans (List.suffix_cons _ _)) row.ready).symm.trans row.own
  obtain ⟨next, sub, _, live, changed⟩ := left_by w (actual path.run) ready arrives row
  obtain ⟨j, le, eq, tail⟩ := SelectedPrefix.suffix sub
  subst next
  cases j with
  | zero => cases tail
  | succ i =>
    rw [prior] at tail
    obtain ⟨rfl, rfl⟩ := List.cons.inj tail
    have lt : i < n := le
    have step := path.taken i lt
    have source := changed_source w (path.cut (Nat.le_of_lt lt)).reaches row.ready row.running step live changed
    have edge := h.landed.arrived.edges i lt
    rw [source] at step edge
    exact ⟨i, lt, rfl, rfl, source, step, edge, own⟩

end Kernel.LandsOn

namespace Kernel.Realized

open DescribeProof DescribeProof.Others PrefixInduction

variable {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {n i : Nat}

/-- When the selected strand has work queued, its transition preserves
the other strands' readable roots and cannot bind their references. -/
theorem LandedOn.pendingOther (land : R.LandedOn ms ss n) (lt : i < n)
    {s : StrandId} {st : Strand P} (source : ss i = .strand s)
    (found : (ms i).strand? s = some st) (due : st.pending ≠ []) :
    OtherEffects (ms i) (ms (i + 1)) (ss i) := by
  have path := land.arrived.cut (show i + 1 ≤ n from lt)
  have here := land.arrivals i (Nat.le_of_lt lt)
  constructor
  · intro t other different lookup _ _
    have ne : t ≠ s := fun eq => different (source.trans (congrArg StepSource.strand eq.symm))
    obtain ⟨events, trace, apart⟩ := (path.pendingEffects here source found due ne lookup).2
    refine ⟨events, trace, ?_⟩
    intro e mem a owner q ts b kind x eq
    apply (apart e mem).1 q ts b kind
    rw [eq]
    exact owner
  · intro t other different _ lookup _ _
    have ne : t ≠ s := fun eq => different (source.trans (congrArg StepSource.strand eq.symm))
    exact (path.pendingEffects here source found due ne lookup).1

private theorem quietOther (path : R.ArrivedOn ms ss i) {src : StepSource}
    (step : stepAt R.code R.env (ms i) src = some (ms (i + 1)))
    (quiet : ∀ t other, src ≠ .strand t → (ms i).strand? t = some other → other.mode = .run →
      OtherStrands.Quiet (StrandLocal.Readable t other.holding) (ms i) (ms (i + 1))) :
    OtherEffects (ms i) (ms (i + 1)) src := by
  constructor
  · intro t other different lookup running _
    obtain ⟨events, trace, apart⟩ := (quiet t other different lookup running).events
    refine ⟨events, trace, ?_⟩
    intro e mem a owner q ts b kind x eq
    apply (apart e mem).1.1 q ts b kind
    rw [eq]
    exact owner
  · intro t other different _ lookup running _
    exact OtherStrands.same_of_quiet path.path.reaches step (quiet t other different lookup running)

/-- Only ordinary rows and waits on children still need a separate
argument. Host production and resumption read the same selected prefix. -/
theorem LandedOn.otherEffects (land : R.LandedOn ms ss n) (lt : i < n)
    (rows : ∀ s st, ss i = .strand s → (ms i).strand? s = some st → st.pending = [] → ¬ st.atHost →
      OtherEffects (ms i) (ms (i + 1)) (.strand s)) :
    OtherEffects (ms i) (ms (i + 1)) (ss i) := by
  have path := land.arrived.cut (Nat.le_of_lt lt)
  have step := land.arrived.path.taken i lt
  cases source : ss i with
  | strand s =>
    rw [source] at step
    have byStrand : stepBy R.code R.env (ms i) s = some (ms (i + 1)) := step
    obtain ⟨_, _, next⟩ := stepBy_next byStrand
    obtain ⟨st, found, _⟩ := (stepStrand_next_shape next).2.1
    by_cases pending : st.pending = []
    · by_cases waiting : st.atHost
      · obtain ⟨k, dest, writes, after, produced, mode⟩ := waiting
        apply quietOther path step
        intro t other different lookup _
        exact path.resumeQuiet byStrand found pending mode (fun eq => different (by rw [eq])) lookup
      · exact rows s st source found pending waiting
    · rw [← source]
      exact land.pendingOther lt source found pending
  | host s =>
    rw [source] at step
    apply quietOther path step
    intro t other _ lookup running
    refine path.productionQuiet step ?_ lookup
    intro eq
    subst t
    obtain ⟨st, _, _, _, _, _, _, found, _, mode, _⟩ := Strands.stepAt_host step
    obtain rfl := Option.some.inj (lookup.symm.trans found)
    cases running.symm.trans mode
  | terminate =>
    rw [source] at step
    obtain ⟨status, _, _, _, _, _, store, trace⟩ := stepAt_terminate step
    constructor
    · intro t other _ lookup running busy
      refine ⟨[{ strand := [], kind := .hostTermination status, origin := [], byHost := true }], ?_, ?_⟩
      · rw [trace path.shape.2.1]
        simp
      · intro e mem a owner q ts b kind
        rw [List.mem_singleton.mp mem] at kind
        cases kind
    · intro t other _ _ lookup running busy
      rw [store]
      exact StrandLocal.SameOn.refl _

/-- A pending step uses the source facts already established at its
strict predecessor, even if the destination has not run a row. -/
theorem LandedOn.sinceEdge (land : R.LandedOn ms ss n) (lt : i < n)
    (others : OtherEffects (ms i) (ms (i + 1)) (ss i)) :
    SinceEdge R.code R.env (ms i) (ms (i + 1)) (ss i) := by
  have here := land.arrived.cut (Nat.le_of_lt lt)
  have history := (land.arrivals i (Nat.le_of_lt lt)).agreed.run
  have shape := here.shape
  refine ⟨land.arrived.path.taken i lt, shape.2.1, fun st mem f hf => (shape.1.2 st mem f hf).1, ?_, others⟩
  intro st live mem running o d tail due ob look state get
  exact here.deliveryValues history.agree (land.facts i lt) live mem running due look get

/-- Follow the selected sources between a row and the new arrival.
The list suffix fixes the turn, including when more than one source could
have produced the same destination. -/
theorem LandedOn.runsSince (land : R.LandedOn ms ss n)
    (others : ∀ j, j < n → ∀ t st, ss j = .strand t → (ms j).strand? t = some st →
      st.pending = [] → ¬ st.atHost → OtherEffects (ms j) (ms (j + 1)) (.strand t))
    {x : Machine P} {later : List (Machine P)} {act : ActId} {s : StrandId} {st : Strand P}
    (found : x.strand? s = some st) (mode : st.mode = .run)
    {g : Frame P} {callers : List (Frame P)} (frames : st.frames = g :: callers) (own : g.act = act)
    (sub : (x :: later) <:+ (ms n :: prior ms n)) (live : (ms n).ended = none)
    (waits : ∀ y rest, (y :: rest) <:+ prior ms n → later.length ≤ rest.length → ∀ h, h.act = act → ¬ Ready y s h) :
    ∃ st', (ms n).strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧
      (∀ b, RootSince (.binding act b) st.pending st'.pending x.store (ms n).store) ∧
      ∃ new : List Event, (ms n).trace = x.trace ++ new.toArray ∧ (∀ e ∈ new, Elsewhere act e) ∧
        ∀ p walk, Pending.release p walk ∈ st.pending → OwedOrMade st'.pending new p walk := by
  refine runs_since_by (R := R) (lands := fun y xs => (y :: xs) <:+ (ms n :: prior ms n)) ?_
    found mode frames own _ _ (actual land.arrived.path.run) (List.suffix_refl _) sub live waits
  intro a b xs _ suffix
  refine ⟨(List.suffix_cons _ _).trans suffix, ?_⟩
  obtain ⟨j, le, rfl, eq⟩ := SelectedPrefix.suffix suffix
  cases j with
  | zero => cases eq
  | succ k =>
    rw [prior] at eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact ⟨ss k, land.sinceEdge (i := k) le (land.otherEffects le (others k le))⟩

#print axioms LandedOn.runsSince

end Kernel.Realized
