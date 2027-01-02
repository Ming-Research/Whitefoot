module

public import Whitefoot.OwnProofs.MemberClock
public import Whitefoot.DescribeProof.CallerRecords

/-! # One numbering for all steps of a recorded history

A path to the same last machine may have different steps. Assign
extra steps to the actual adjacent pairs, from newest to oldest. -/

@[expose] public section

namespace Kernel.DescribeProof

open InOrder.Numbering

variable {C P : Type} [Code C P] [PointReading P] {c : C} {env : Env}
  {m : Machine P} {xs : List (Machine P)} {sizes : Extra}

def TimedHistory (c : C) (env : Env) (sizes : Extra) : List (Machine P) → Prop
  | [] => False
  | [u] => u = Machine.start c
  | v :: u :: ys => (∃ src, InOrder.Timed c env sizes u src v) ∧ TimedHistory c env sizes (u :: ys)

private theorem timed_before_history (ex : Execution c env (m :: xs))
    {K : Extra → Prop} (later : InOrder.Unaffected K m) (some_ : ∃ e, K e) :
    ∃ e, TimedHistory c env e (m :: xs) ∧ K e := by
  induction xs generalizing m K with
  | nil =>
    obtain ⟨e, ok⟩ := some_
    exact ⟨e, show m = Machine.start c from ex, ok⟩
  | cons u ys ih =>
    obtain ⟨⟨src, step⟩, prev⟩ := execution_tail ex
    obtain ⟨safe, possible⟩ := InOrder.timed_step (newest_reached prev) step later some_
    obtain ⟨e, timed, edge, ok⟩ := ih prev safe possible
    refine ⟨e, ?_, ok⟩
    rw [TimedHistory]
    exact ⟨⟨src, edge⟩, timed⟩

theorem TimedHistory.choose (ex : Execution c env (m :: xs)) :
    ∃ e, TimedHistory c env e (m :: xs) := by
  obtain ⟨e, timed, _⟩ := timed_before_history ex (K := fun _ => True)
    (fun _ _ _ _ _ _ => trivial) ⟨fun _ _ => 0, trivial⟩
  exact ⟨e, timed⟩

theorem TimedHistory.suffix (h : TimedHistory c env sizes (m :: xs))
    {u : Machine P} {ys : List (Machine P)} (sub : u :: ys <:+ m :: xs) :
    TimedHistory c env sizes (u :: ys) := by
  induction xs generalizing m with
  | nil =>
    rcases List.suffix_cons_iff.mp sub with eq | short
    · rw [eq]; exact h
    · have := short.length_le
      simp at this
  | cons v zs ih =>
    rcases List.suffix_cons_iff.mp sub with eq | short
    · rw [eq]; exact h
    · rw [TimedHistory] at h
      exact ih h.2 short

theorem TimedHistory.path (h : TimedHistory c env sizes (m :: xs)) :
    StepPath (InOrder.Timed c env sizes) (Machine.start c) m := by
  induction xs generalizing m with
  | nil =>
    rw [TimedHistory] at h
    rw [h]
    exact .refl _
  | cons u ys ih =>
    rw [TimedHistory] at h
    obtain ⟨⟨src, step⟩, prev⟩ := h
    exact (ih prev).tail step

#print axioms TimedHistory.choose
#print axioms TimedHistory.suffix
#print axioms TimedHistory.path

end Kernel.DescribeProof
