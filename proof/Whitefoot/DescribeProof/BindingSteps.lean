import Whitefoot.DescribeProof.BoundStates
import Whitefoot.OwnProofs.BegunFrames

/-!
# The step that records a new reference (part L8, #2187)

A record can belong to the activation the step calls, or to the
activation executing the row. In the former case the argument's
selection comes from the calling frame. A start passes only values.
-/

namespace Kernel.DescribeProof.BoundStates

open ExitFacts ExitHistory Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
  {m n : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {u : Store} {es : List RowEvent}
  {ctl : Control P} {act : ActId} {name : String} {o : ObjId}

/-- Unless the row ends an atomic statement, every object it holds
is still held by its strand after the control takes effect. -/
theorem row_still (reach : R.run.Reached m) (step : stepAt R.code R.env m (.strand s) = some n)
    (run : R.run.Running m s st f) (res : R.result m st f = .ok u es ctl)
    (other : ∀ q, ctl ≠ .atomicEnd q) (held : o ∈ st.holding) :
    n.heldAt o (.statement f.act.1) = true := by
  obtain ⟨⟨atM, _, _⟩, live, found, _, _, rest, stack⟩ := run
  have path := Realized.run_at.mp atM
  have own : f.act.1 = s :=
    (frame_ids reach live (List.mem_of_find?_eq_some found) f (by rw [stack]; exact List.mem_cons_self)).trans
      (ExitOthers.strand_id found)
  rw [own]
  have was : m.heldAt o (.statement s) = true := HandleSteps.statement_iff.mpr ⟨st, found, .inl held⟩
  rcases HandleSteps.statements_lose path step was with still | ⟨_, e, mem, kind⟩
  · exact still
  have busy : ¬ StepUses.Idle e.kind := by
    intro idle
    have no := idle o
    simp [kind, EvKind.usesObject, EvKind.objectUse] at no
  obtain ⟨s', x, before, src, look, made⟩ :=
    HandleSteps.src_of path step mem (fun idle => (busy idle).elim)
  cases src
  obtain rfl := Option.some.inj (found.symm.trans look)
  rw [kind] at made busy
  cases made with
  | idle h => exact (busy h).elim
  | complete _ ran =>
    have same := (List.cons.inj (ran.frames.symm.trans stack)).1
    have row := ran.row
    rw [same] at row
    unfold Realized.result at res
    rw [res] at row
    exact (other _ (RowResult.ok.inj row).2.2).elim

/-- An argument binding that uses an object can only be from a call in
the same strand. The row's entry records and open statement cover it. -/
theorem passed_held (reach : R.run.Reached m) (step : stepAt R.code R.env m (.strand s) = some n)
    (run : R.run.Running m s st f) (res : R.result m st f = .ok u es ctl)
    {args : List (String × Held)} (passes : FrameSteps.PassesTo m.counts f.origin ctl act args)
    (passed : FrameSteps.Unrecorded m.trace act → FrameSteps.Passed n.trace act args)
    {i : Nat} {ts : List Place} {b : RefSupport}
    (last : lastBind n.trace (.binding act name) = some (i, ts, b)) (uses : UsesState ts b o) :
    n.heldAt o (.statement act.1) = true := by
  have fresh : ¬ FrameStep.Allocated m act := by
    rcases passes with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact BegunFrames.call_unnumbered _
    · exact BegunFrames.start_unnumbered _
    · exact BegunFrames.call_unnumbered _
  obtain ⟨v, arg, target, rfl⟩ := passed (FrameSteps.unrecorded reach act fresh) name i ts b last
  obtain ⟨rest, stack⟩ := run.2.2.2.2.2
  have leaves := StateHeld.row_leaves atomicStackHolds reach run stack res
  rcases passes with ⟨entry, dests, next, rfl, rfl⟩ | ⟨entry, dest, next, walk, rfl, _⟩ | ⟨entry, rel, rfl, rfl⟩
  · have frame : f ∈ st.frames := by rw [stack]; exact List.mem_cons_self
    have origin := StackOrder.frameOrigin reach (List.mem_of_find?_eq_some run.2.2.1) f frame
    change n.heldAt o (.statement f.origin) = true
    rw [origin]
    refine row_still reach step run res (fun _ eq => by cases eq) ?_
    rcases leaves.uses entry args dests next rfl o (.inl ⟨name, v, ts, arg, target, uses⟩) with held | named
    · exact held.1
    · exact StateHeld.named_held atomicStackHolds reach run.2.1 run.2.2.1 f frame o named
  · have none_ : v.targets = none := leaves.starts entry args dest next walk rfl _ arg
    rw [none_] at target
    cases target
  · have frame : f ∈ st.frames := by rw [stack]; exact List.mem_cons_self
    have origin := StackOrder.frameOrigin reach (List.mem_of_find?_eq_some run.2.2.1) f frame
    change n.heldAt o (.statement f.origin) = true
    rw [origin]
    exact row_still reach step run res (fun _ eq => by cases eq)
      (StateHeld.named_held atomicStackHolds reach run.2.1 run.2.2.1 f frame o
        (leaves.tails entry args rel rfl o ⟨name, v, ts, arg, target, uses⟩))

/-- The remaining case is a binding made by the row itself. Its entry
in the row's event list is the one still recorded after the control. -/
theorem bound_of_rows (rows : ∀ {m n s st f u es ctl}, R.run.Reached m →
    stepAt R.code R.env m (.strand s) = some n → n.ended = none →
    R.run.Running m s st f → R.result m st f = .ok u es ctl → act = f.act →
    ∀ i ts b, lastBind (m.afterRow st.id u es).trace (.binding act name) = some (i, ts, b) →
      RowEvent.refBind (.binding act name) ts b ∈ es →
      ∀ o, UsesState ts b o → n.heldAt o (.statement act.1) = true) :
    BoundHere R act name := by
  intro m n src reach _ step live i ts b last le o uses
  have new : lastBind m.trace (.binding act name) ≠ some (i, ts, b) :=
    fun old => Nat.not_lt_of_le le (OtherSteps.last_below old)
  cases src with
  | host sid =>
    have quiet := FrameSteps.production_silent step fun _ _ _ _ _ found mode =>
      (HostCalls.supplied_waiting reach.1 reach.2.2.1 (List.mem_of_find?_eq_some found) mode).1
    exact (new ((quiet _).symm.trans last)).elim
  | terminate =>
    obtain ⟨_, ended, _⟩ := stepAt_terminate step
    rw [ended] at live
    cases live
  | strand sid =>
    obtain ⟨z, eff, raw⟩ := stepBy_next step
    obtain rfl := ReplaySteps.commitOf step raw
    rcases FrameSteps.step_records reach raw act with quiet |
        ⟨_, _, _, _, _, _, _, run, res, passes, passed⟩ |
        ⟨st, f, u, es, ctl, run, res, own, quiet⟩
    · exact (new ((quiet name).symm.trans last)).elim
    · exact passed_held reach step run res passes passed last uses
    · have record := (quiet name).symm.trans last
      refine rows reach step live run res own i ts b record ?_ o uses
      rw [RowKept.trace_after _ (recording reach)] at record
      rcases FrameSteps.bound_or_old _ _ record with mem | old
      · obtain ⟨x, hx, eq⟩ := List.mem_map.mp mem
        cases x with
        | access => cases eq
        | refBind =>
          simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at eq
          obtain ⟨rfl, rfl, rfl⟩ := eq
          exact hx
      · exact (new old).elim

end Kernel.DescribeProof.BoundStates
