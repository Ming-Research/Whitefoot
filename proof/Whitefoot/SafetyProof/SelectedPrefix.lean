module

public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.OwnProofs.Interface

/-! # Choices along one execution

The sequence records machines, but not which source supplied each edge.
A restriction keeps both functions, including when different executions
end at the same machine. Only indices within the bound are inspected.
-/

@[expose] public section


namespace Kernel

structure SelectedPrefix {C P : Type} [Code C P] (c : C) (env : Env)
    (ms : Nat → Machine P) (sources : Nat → StepSource) (n : Nat) : Prop where
  start : ms 0 = Machine.start c
  taken : ∀ i, i < n → stepAt c env (ms i) (sources i) = some (ms (i + 1))

namespace SelectedPrefix

open ReadyArrivalsProof

variable {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P}
  {sources : Nat → StepSource} {n k : Nat}

theorem run (h : SelectedPrefix c env ms sources n) : RunTo c env ms n :=
  ⟨h.start, fun i lt => ⟨sources i, h.taken i lt⟩⟩

theorem select (h : RunTo c env ms n) : ∃ ss, SelectedPrefix c env ms ss n := by
  classical
  exact ⟨fun i => if lt : i < n then Classical.choose (h.2 i lt) else .terminate,
    h.1, fun i lt => by simp only [dite_eq_left lt]; exact Classical.choose_spec (h.2 i lt)⟩

theorem cut (h : SelectedPrefix c env ms sources n) (le : k ≤ n) :
    SelectedPrefix c env ms sources k :=
  ⟨h.start, fun i lt => h.taken i (Nat.lt_of_lt_of_le lt le)⟩

theorem extend (h : SelectedPrefix c env ms sources n)
    (step : stepAt c env (ms n) (sources n) = some (ms (n + 1))) :
    SelectedPrefix c env ms sources (n + 1) := by
  refine ⟨h.start, fun i lt => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
  · exact h.taken i earlier
  · exact step

theorem reaches (h : SelectedPrefix c env ms sources n) :
    Reaches c env (Machine.start c) (ms n) :=
  execution_reaches (PrefixInduction.actual h.run) _ _ (fromStart_last _ _)

end SelectedPrefix

namespace ArrivalValues

open ReadyArrivalsProof

theorem taken_increases {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {n : Nat}
    (run : RunTo c env ms n) : ∀ j ≤ n, ∀ i < j, (ms i).taken < (ms j).taken := by
  have inc : ∀ i < n, (ms i).taken < (ms (i + 1)).taken := by
    intro i hi
    obtain ⟨s, step⟩ := run.2 i hi
    have earlier : RunTo c env ms i := ⟨run.1, fun j hj => run.2 j (Nat.lt_trans hj hi)⟩
    exact StrandSteps.taken_lt (execution_reaches (PrefixInduction.actual earlier) _ _ (fromStart_last _ _)) step
  intro j
  induction j with
  | zero => intro _ i hi; omega
  | succ j ih =>
    intro hj i hi
    have lt := inc j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact Nat.lt_trans (ih (by omega) i h) lt
    · exact lt

theorem index_eq {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {n : Nat}
    (run : RunTo c env ms n) {i j : Nat} (hi : i ≤ n) (hj : j ≤ n) (eq : ms j = ms i) : j = i := by
  have grows := taken_increases run
  rcases Nat.lt_trichotomy j i with h | h | h
  · exact False.elim ((Nat.ne_of_lt (grows i hi j h)) (congrArg Machine.taken eq))
  · exact h
  · exact False.elim ((Nat.ne_of_lt (grows j hj i h)) (congrArg Machine.taken eq.symm))

/-- The ordinal of a turn on a given execution can be recovered from
its machine. This makes no uniqueness claim about histories. -/
theorem oneRun {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {n : Nat}
    (run : RunTo c env ms n) (v : Nat → Frame P → Valuation) :
    ∃ val : Machine P → Frame P → Valuation, ∀ i ≤ n, val (ms i) = v i := by
  classical
  refine ⟨fun m => v (Classical.epsilon fun j => j ≤ n ∧ ms j = m), ?_⟩
  intro i hi
  have unique : ∀ j, j ≤ n ∧ ms j = ms i → j = i := fun _ h => index_eq run hi h.1 h.2
  have ex : ∃ j, j ≤ n ∧ ms j = ms i := ⟨i, hi, rfl⟩
  exact congrArg v (unique _ (Classical.epsilon_spec ex))

/-- Extend the chosen valuation after the next turn becomes available.
The old function can have arbitrary values away from the old prefix. -/
theorem extendValues {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P}
    {sources : Nat → StepSource} {n : Nat} (h : SelectedPrefix c env ms sources (n + 1))
    (old : Machine P → Frame P → Valuation) (next : Frame P → Valuation) :
    ∃ val : Machine P → Frame P → Valuation,
      (∀ i ≤ n, val (ms i) = old (ms i)) ∧ val (ms (n + 1)) = next := by
  obtain ⟨val, atTurn⟩ := oneRun h.run (fun i => if i ≤ n then old (ms i) else next)
  refine ⟨val, fun i le => ?_, ?_⟩
  · exact (atTurn i (Nat.le_succ_of_le le)).trans (ite_eq_left le)
  · exact (atTurn _ (Nat.le_refl _)).trans (ite_eq_right (Nat.not_succ_le_self n))

end ArrivalValues

end Kernel
