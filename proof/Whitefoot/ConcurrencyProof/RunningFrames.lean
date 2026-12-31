module

public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.ReadyArrivalsProof

/-!
# A strand with a row to run has a frame

A machine reports a strand that has not completed, owes no step and has no
frame as stuck. No execution of any code reaches one (`runningFrames`): a
strand loses its last frame only as it completes, or as it comes to owe the
end of that frame's activation, a step that completes it.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace RunningFrames

open FrameStep ReadyArrivalsProof

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-- A strand has completed, has a frame, or owes the end of an activation
after everything else it owes. -/
def Framed (st : Strand P) : Prop :=
  st.completed = true ∨ st.frames ≠ [] ∨ ∃ qs act, st.pending = qs ++ [.drop act]

omit [Code C P] in
private theorem goto_frames {st : Strand P} {next : P} (h : st.frames ≠ []) :
    (Strand.goto st next).frames ≠ [] := by
  unfold Strand.goto
  split
  · exact List.cons_ne_nil _ _
  · exact h

omit [Code C P] in
private theorem goto_id {st : Strand P} {next : P} : (Strand.goto st next).id = st.id := by
  unfold Strand.goto
  split <;> rfl

private theorem still_owes {p : Pending} {rest more : List Pending} (h : ∃ qs act, p :: rest = qs ++ [.drop act])
    (other : ∀ act, p ≠ .drop act) : ∃ qs act, more ++ rest = qs ++ [Pending.drop act] := by
  obtain ⟨qs, act, eq⟩ := h
  cases qs with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at eq
    exact absurd eq.1 (other act)
  | cons q qs =>
    simp only [List.cons_append, List.cons.injEq] at eq
    exact ⟨more ++ qs, act, by rw [eq.2, List.append_assoc]⟩

omit [Code C P] in
private theorem control_framed {m n : Machine P} {st y : Strand P} {f : Frame P} {callers : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff e : List Effect} {s : StrandId}
    (h : applyControl env m st f callers ctl accs eff = .next n e) (id : st.id = s)
    (frames : st.frames ≠ []) (still : ∀ y, m.strand? s = some y → y.frames ≠ []) (hy : n.strand? s = some y) : Framed y := by
  cases ctl <;> simp only [applyControl] at h
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       rw [setStrand_found hy id]
       first
         | exact .inr (.inl (List.cons_ne_nil _ _))
         | exact .inr (.inl frames)
         | exact .inl rfl
         | exact .inr (.inr ⟨[_], _, rfl⟩)
         | exact .inr (.inl (by simp)))
    | (cases h
       refine .inr (.inl (still y ?_))
       rw [← hy]
       refine Eq.symm (StrandOrigins.strand?_same ?_ s)
       first
         | exact Machine.emit_strands _ _ _
         | exact (OwnStep.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _))

private theorem step_framed {m n : Machine P} {s : StrandId} {e : List Effect} {st y : Strand P}
    (h : stepStrand c env m s = .next n e) (hs : m.strand? s = some st) (old : Framed st)
    (hy : n.strand? s = some y) : Framed y := by
  obtain ⟨live, ⟨st', hs', active⟩, room⟩ := stepStrand_next_shape h
  cases hs.symm.trans hs'
  have id : st.id = s := by simpa using List.find?_some hs
  have owes : st.frames ≠ [] ∨ ∃ qs act, st.pending = qs ++ [.drop act] := old.resolve_left (by simp [active])
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i p rest hp
    have hp : st.pending = p :: rest := hp
    rw [hp] at owes
    cases p with
    | release q walk =>
      simp only [pendingStep] at h
      split at h
      · cases h
        rw [setStrand_found hy id]
        exact .inr (owes.imp (fun f => f) fun o => still_owes o fun _ eq => by cases eq)
      · cases h
    | endOfLife o r =>
      simp only [pendingStep] at h
      split at h
      · cases h
        rw [setStrand_found hy id]
        exact .inr (owes.imp (fun f => f) fun o => still_owes o fun _ eq => by cases eq)
      · cases h
    | drop act =>
      simp only [pendingStep] at h
      split at h
      · cases h
      · cases h
        rw [setStrand_found hy id]
        rcases owes with frames | ⟨qs, act', eq⟩
        · exact .inr (.inl frames)
        · cases qs with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at eq
            by_cases frames : st.frames = []
            · refine .inl ?_
              simp [frames, eq.2]
            · exact .inr (.inl frames)
          | cons q qs =>
            simp only [List.cons_append, List.cons.injEq] at eq
            exact .inr (.inr ⟨qs, act', eq.2⟩)
  · rename_i hp
    have hp : st.pending = [] := hp
    have frames : st.frames ≠ [] := owes.resolve_right fun ⟨qs, act, eq⟩ => by
      rw [hp] at eq
      exact List.append_ne_nil_of_right_ne_nil qs (List.cons_ne_nil _ _) eq.symm
    split at h
    · simp only [rowStep] at h
      split at h
      · cases h
      · split at h
        · cases h
        · refine control_framed h id frames (fun y there => ?_) hy
          have there : m.strand? s = some y :=
            (StrandOrigins.strand?_same
              (by rw [Machine.noteClaims_strands, Machine.emit_strands]) s).symm.trans there
          rw [hs] at there
          cases there
          exact frames
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
            rw [setStrand_found hy (goto_id.trans id)]
            exact .inr (.inl (goto_frames frames))
          · cases h
        · cases h
    · split at h
      · cases h
      · split at h
        · cases h
          rw [setStrand_found hy (goto_id.trans id)]
          exact .inr (.inl (goto_frames frames))
        · cases h
    · simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           rw [setStrand_found hy id]
           exact .inr (.inl frames))
        | (cases h
           rw [setStrand_found hy (goto_id.trans id)]
           exact .inr (.inl (goto_frames frames)))

private theorem produce_framed {m n : Machine P} {s : StrandId} {st y : Strand P}
    (h : produceStep env m s = some n) (hs : m.strand? s = some st) (old : Framed st)
    (hy : n.strand? s = some y) : Framed y := by
  have id : st.id = s := by simpa using List.find?_some hs
  simp only [produceStep, hs] at h
  split at h
  · split at h
    · split at h
      · cases h
        rw [setStrand_found hy id]
        exact old
      · cases h
    · cases h
  · cases h

/-- Every strand of a reached machine is framed. -/
theorem framed {m : Machine P} (reach : Reaches c env (Machine.start c) m) :
    ∀ s st, m.strand? s = some st → Framed st := by
  refine reaches_invariant (c := c) (env := env) (m₀ := Machine.start c)
    (fun m : Machine P => ∀ s st, m.strand? s = some st → Framed st) ?_ ?_ reach
  · intro s st hs
    have eq : st = { id := [], frames :=
        [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] } :=
      List.mem_singleton.mp (List.mem_of_find?_eq_some hs)
    subst eq
    exact .inr (.inl (List.cons_ne_nil _ _))
  intro m n src here old step t y hy
  have moved := StrandOrigins.moved (inv_reaches here (inv_start c)) (StrandOrigins.everyone here) step
  have others : src ≠ .terminate → t ≠ src.concerns → Framed y := by
    intro live ne
    obtain ⟨_, _, _, mv⟩ := moved.resolve_left live
    rcases mv.others t y ne hy with there | ⟨begun, _⟩
    · exact old t y there
    · obtain ⟨p, frames⟩ := begun.frames
      exact .inr (.inl (by rw [frames]; exact List.cons_ne_nil _ _))
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact old t y hy)
  | host s =>
    by_cases own : t = s
    · subst own
      simp only [stepAt] at step
      split at step
      · cases there : m.strand? t with
        | none => simp [produceStep, there] at step
        | some st => exact produce_framed step there (old t st there) hy
      · cases step
    · exact others (fun eq => by cases eq) own
  | strand s =>
    by_cases own : t = s
    · subst own
      have step : stepBy c env m t = some n := step
      obtain ⟨n', e, next⟩ := stepBy_next step
      obtain ⟨_, ⟨st, there, _⟩, _⟩ := stepStrand_next_shape next
      simp only [stepBy, next] at step
      split at step
      · cases step
        exact step_framed next there (old t st there) hy
      · cases step
    · exact others (fun eq => by cases eq) own

end RunningFrames

/-- At a reached machine, a strand that has not completed and owes no step has
a frame. -/
theorem runningFrames {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) {s : StrandId} {st : Strand P} (hs : m.strand? s = some st)
    (active : st.completed = false) (owes : st.pending = []) : st.frames ≠ [] := by
  rcases RunningFrames.framed reach s st hs with done | frames | ⟨qs, act, eq⟩
  · rw [active] at done
    cases done
  · exact frames
  · rw [owes] at eq
    exact absurd eq.symm (List.append_ne_nil_of_right_ne_nil qs (List.cons_ne_nil _ _))

end Kernel
