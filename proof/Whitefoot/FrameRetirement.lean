module

public import Whitefoot.FrameHistory
public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.StrandJoins

/-! # The end of an invocation on a return step

An entry returning from the main strand ends execution. Every other
return removes the running frame, even if releasing a discarded result
will require further work on the same strand.
-/

@[expose] public section


namespace Kernel.FrameSlot

open Strands

variable {P C : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {below : List (Frame P)}
  {out : Store} {events : List RowEvent} {results : List Owned}

theorem pop (step : stepBy c env m s = some n) (found : m.strand? s = some st)
    (empty : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: below)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok out events (.ret results))
    (inner : s ≠ [] ∨ below ≠ []) :
    ∃ next, n.strand? s = some next ∧ FrameStep.ReturnedTo st.attempt below next := by
  obtain ⟨_, windows, z, e, control, rfl⟩ := ReplaySteps.rowNextOfWith step found empty mode stack row
  rw [ExitOthers.commit_strand?]
  have put : ∀ x : Strand P, z.strands = setL m.strands x → st.id = x.id → z.strand? s = some x := by
    intro x changed id
    show strandAt z.strands s = some x
    rw [changed]
    exact strandAt_setL_self found id
  cases below with
  | cons g rest =>
    obtain ⟨y, wrote, resume, _⟩ := applyControl_ret_cons control
    have present : y.strand? s = some st := by
      unfold Machine.strand?
      rw [writePairs_strands wrote, Machine.dropActivation_strands, Machine.emit_strands,
        ReplaySteps.stamped_strands]
      exact found
    exact FrameStep.resume_stack (st := { st with steps := st.steps + 1, windows, frames := g :: rest })
      present (ExitOthers.strand_id found) resume
  | nil =>
    rcases (StrandJoins.ret_last control).2 with ⟨main, _⟩ | ⟨res, changed, _⟩ | ⟨walk, changed⟩
    · exact (inner.elim (fun h => h ((ExitOthers.strand_id found).symm.trans main)) (fun h => h rfl)).elim
    · rw [ReplaySteps.stamped_strands] at changed
      exact ⟨_, put _ changed rfl, .inl rfl⟩
    · rw [ReplaySteps.stamped_strands] at changed
      exact ⟨_, put _ changed rfl, .inl rfl⟩

/-- The first cut after the pop interrupts the interval. In particular,
even an identical ready frame in a later cut is a different invocation. -/
theorem pop_breaks {before later : List (Machine P)}
    (step : stepBy c env m s = some n) (found : m.strand? s = some st)
    (empty : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: below)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok out events (.ret results))
    (inner : s ≠ [] ∨ below ≠ []) (suffix : (n :: m :: before) <:+ later) :
    ¬ (FrameSlot.mk s st.frames.tail.length f.act).Through (m :: before) later := by
  intro same
  have liveAt := same.present n (m :: before) (List.suffix_cons _ _) suffix
  obtain ⟨next, look, frames⟩ := pop step found empty mode stack row inner
  rw [stack, List.tail_cons] at liveAt
  simp [live, frame?, look, List.getElem?_eq_none (show next.frames.reverse.length ≤ below.length by
    rw [List.length_reverse, frames.length])] at liveAt

/-- No extension of this very history can reuse the old installation.
The row-visible number and the stack depth may both recur. -/
theorem retired {before later : List (Machine P)} {k : Nat}
    (birth : (FrameSlot.mk s below.length f.act).born? (m :: before) = some k)
    (step : stepBy c env m s = some n) (found : m.strand? s = some st)
    (empty : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: below)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok out events (.ret results))
    (inner : s ≠ [] ∨ below ≠ []) (suffix : (n :: m :: before) <:+ later) :
    (FrameSlot.mk s below.length f.act).born? later ≠ some k := by
  intro same
  have ended := pop_breaks step found empty mode stack row inner suffix
  rw [stack, List.tail_cons] at ended
  exact ended ((born_iff birth ((List.suffix_cons _ _).trans suffix)).mp same)

private theorem other_top {g : Frame P} (found : m.strand? s = some st)
    (stack : st.frames = g :: below) (different : g.act ≠ f.act) :
    (FrameSlot.mk s below.length f.act).live m = false := by
  simp [live, frame?, found, stack, List.reverse_cons, different]

/-- The new frame takes the same depth immediately. The pending drop
belongs to the old activation, even on a transfer to the same point. -/
theorem tail_birth {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))} (before : List (Machine P))
    (step : stepBy c env m s = some n) (found : m.strand? s = some st)
    (empty : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: below)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok out events (.tail entry args rel))
    (numbered : f.act.2 < (m.counts f.act.1).acts) :
    let fresh := (f.origin, (m.counts f.origin).acts)
    (FrameSlot.mk s below.length f.act).live n = false ∧
      (FrameSlot.mk s below.length fresh).born? (n :: m :: before) = some (m :: before).length := by
  let a := (f.origin, (m.counts f.origin).acts)
  let next : Frame P := { point := entry, act := a, dests := f.dests, origin := f.origin }
  have diff : f.act ≠ a := by
    intro same
    rw [same] at numbered
    exact (Nat.lt_irrefl _ numbered)
  have absent := other_top (f := next) found stack diff
  obtain ⟨z, e, control, rfl⟩ := ReplaySteps.rowNextOfPlain step found empty mode stack row rfl
  have changed := tail_strands control
  rw [ReplaySteps.rowMachine_strands, ReplaySteps.rowMachine_counts] at changed
  have after : ∃ x, (commit z e).strand? s = some x ∧ x.frames = next :: below := by
    have named : st.id = s := ExitOthers.strand_id found
    rw [ExitOthers.commit_strand?]
    refine ⟨_, ReplaySteps.found (n := z) found ?_ changed, rfl⟩
    exact named
  obtain ⟨x, lookup, frames⟩ := after
  refine ⟨other_top (f := f) lookup frames diff.symm, ?_⟩
  change (FrameSlot.mk s below.length next.act).born? _ = _
  simp [born?, at_top lookup frames, absent]

end Kernel.FrameSlot
