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
    (others : ∀ j, j < n →
      (∀ t st, ss j = .strand t → (ms j).strand? t = some st → st.pending = []) →
      OtherEffects (ms j) (ms (j + 1)) (ss j))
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
    refine ⟨ss k, land.sinceEdge (i := k) le ?_⟩
    by_cases pending : ∃ t st, ss k = .strand t ∧ (ms k).strand? t = some st ∧ st.pending ≠ []
    · obtain ⟨_, _, source, found, due⟩ := pending
      exact land.pendingOther le source found due
    · exact others k le fun t st source found => Classical.byContradiction fun due =>
        pending ⟨t, st, source, found, due⟩

#print axioms LandedOn.runsSince

end Kernel.Realized
