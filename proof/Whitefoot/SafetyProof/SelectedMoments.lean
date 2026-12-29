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

open DescribeProof OtherSteps

/-- A pending step uses only the selected edges through its source and
the source facts already established at that strict predecessor. -/
theorem LandedOn.ownStep {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
    {ms : Nat → Machine P} {ss : Nat → StepSource} {n i : Nat}
    (land : R.LandedOn ms ss n) (lt : i < n) {s : StrandId} {st : Strand P} {m' : Machine P}
    (found : (ms i).strand? s = some st) (mode : st.mode = .run) {g : Frame P}
    {callers : List (Frame P)} (frames : st.frames = g :: callers) (waits : ¬ Ready (ms i) s g)
    (step : stepBy R.code R.env (ms i) s = some m') :
    ∃ st', m'.strand? s = some st' ∧ st'.mode = .run ∧ st'.frames = g :: callers ∧
      (∀ r, RootSince r st.pending st'.pending (ms i).store m'.store) ∧
      ∃ new : List Event, m'.trace = (ms i).trace ++ new.toArray ∧ (∀ e ∈ new, Unbinding e) ∧
        ∀ p walk, Pending.release p walk ∈ st.pending → OwedOrMade st'.pending new p walk := by
  have here := land.arrived.cut (Nat.le_of_lt lt)
  have history := (land.arrivals i (Nat.le_of_lt lt)).agreed.run
  refine own_step_at here.shape.2.1 ?_ found mode frames waits step
  intro live mem running o d tail due ob look state get
  exact here.deliveryValues history.agree (land.facts i lt) live mem running due look get

end Kernel.Realized
