module

public import Whitefoot.ConcurrencyProof.StateAccesses
public import Whitefoot.ConcurrencyProof.StepCounts
public import Whitefoot.ConcurrencyProof.StrandSteps
public import Whitefoot.DescribeProof.MemberRunBetween
public import Whitefoot.DescribeProof.Moments

/-! # Scope exits on a single history

Follow one pending release until the strand is ready again. Only the
event of consumption is needed, regardless of the other objects or
stores changed while the strand was waiting. -/

@[expose] public section

namespace Kernel.DescribeProof

open ReadyArrivalsProof

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
    {s : StrandId} {st : Strand P} {p : Place} {walk : Owned → List ObjId}

private theorem release_or_pending (reach : Reaches c env (Machine.start c) m)
    {source : StepSource} (step : stepAt c env m source = some n) (live : n.ended = none)
    (found : m.strand? s = some st) (mode : st.mode = .run)
    (owed : Pending.release p walk ∈ st.pending) :
    (∃ y, n.strand? s = some y ∧ y.mode = .run ∧ Pending.release p walk ∈ y.pending) ∨
    ∃ e ∈ stepEvents m n, e.kind = .access { kind := .consume, place := p } := by
  by_cases own : source.concerns = s
  · have turn : stepBy c env m s = some n := by
      cases source with
      | strand t =>
        have same : t = s := own
        subst t
        exact step
      | host t =>
        have same : t = s := own
        subst t
        obtain ⟨_, _, _, _, _, _, _, look, _, wait, _⟩ := Strands.stepAt_host step
        cases found.symm.trans look
        rw [mode] at wait
        cases wait
      | terminate =>
        have ended := terminate_ended step
        rw [live] at ended
        cases ended
    have record := (FrameReach.struct_reaches reach).inv.record
    have sid := ExitOthers.strand_id found
    have set : ∀ (M : Machine P) (X : Strand P) (e : List Effect), M.strands = m.strands → X.id = s →
        (commit (M.setStrand X) e).strand? s = some X := by
      intro M X e same id_
      rw [ExitOthers.commit_strand?]
      refine FrameStep.strand?_setStrand_self M (y := st) id_ ?_
      unfold Machine.strand?
      rw [same]
      exact found
    cases due : st.pending with
    | nil => rw [due] at owed; cases owed
    | cons head tail =>
      rw [due] at owed
      cases head with
      | release q w =>
        obtain ⟨M, pend, eff, released, after⟩ := ConsumeKeeps.release_step_shape turn found due
        rcases List.mem_cons.mp owed with eq | rest
        · cases eq
          obtain ⟨e, more, tr, kind, _⟩ := release_events released record
          have grows : n.trace = m.trace ++ (e :: more).toArray := by rw [after]; exact tr
          rw [StepCounts.stepEvents_append (m := m) (n := n) (new := e :: more) (by rw [grows]; simp)]
          exact .inr ⟨e, List.mem_cons_self, kind⟩
        obtain ⟨_, _, ext, _⟩ := ConsumeKeeps.release_shape released
        rw [after]
        exact .inl ⟨{ st with steps := st.steps + 1, pending := pend ++ tail },
          set _ _ _ ext.strands sid, mode, List.mem_append_right _ rest⟩
      | endOfLife o receiver =>
        obtain ⟨M, pend, ends, after⟩ := ConsumeKeeps.endOfLife_step_shape turn found due
        obtain ⟨strands, _⟩ := ConsumeKeeps.life_unbinding ends record
        rw [after]
        exact .inl ⟨{ st with steps := st.steps + 1, pending := pend ++ tail }, set _ _ _ strands sid, mode,
          List.mem_append_right _ ((List.mem_cons.mp owed).resolve_left nofun)⟩
      | drop act =>
        obtain ⟨X, _, same, _, ⟨pend, mode'⟩, after⟩ := OwedRetire.drop_step_shape turn found due
        rw [after]
        refine .inl ⟨X, set _ _ _ (by rw [Machine.dropActivation_strands, Machine.emit_strands]) same,
          mode'.trans mode, ?_⟩
        rw [pend]
        exact (List.mem_cons.mp owed).resolve_left nofun
  exact .inl ⟨st, StrandSteps.otherKeeps reach step found (Ne.symm own), mode, owed⟩

theorem released_before_ready (reach : Reaches c env (Machine.start c) m)
    (path : Reaches c env m n) (found : m.strand? s = some st) (mode : st.mode = .run)
    (owed : Pending.release p walk ∈ st.pending) {f : Frame P} (ready : Ready n s f)
    {new : List Event} (trace : n.trace = m.trace ++ new.toArray) :
    ∃ e ∈ new, e.kind = .access { kind := .consume, place := p } := by
  induction path generalizing st new with
  | refl =>
    obtain ⟨_, _, look, _, empty, _⟩ := ready
    cases found.symm.trans look
    rw [empty] at owed
    cases owed
  | step m u n source step rest ih =>
    have live : u.ended = none := by
      cases rest with
      | refl => exact ready.1
      | step _ _ _ _ next => exact running_of_stepAt next
    obtain ⟨first, one⟩ := StateOrder.step_pre reach step
    obtain ⟨later, two⟩ := prefix_of_reaches (reach.tail step) rest
    have shape : new = first ++ later := by
      have eq := congrArg Array.toList trace
      rw [FrameStep.trace_toList_append, ← two, ← one, List.append_assoc] at eq
      exact (List.append_cancel_left eq).symm
    rw [shape]
    rcases release_or_pending reach step live found mode owed with ⟨y, look, run, due⟩ | made
    · have tr : n.trace = u.trace ++ later.toArray := by
        apply Array.ext'
        rw [FrameStep.trace_toList_append, two]
      obtain ⟨e, mem, kind⟩ := ih (reach.tail step) look run due ready tr
      exact ⟨e, List.mem_append_right _ mem, kind⟩
    · rw [StepCounts.stepEvents_append one.symm] at made
      obtain ⟨e, mem, kind⟩ := made
      exact ⟨e, List.mem_append_left _ mem, kind⟩

#print axioms released_before_ready

end Kernel.DescribeProof
