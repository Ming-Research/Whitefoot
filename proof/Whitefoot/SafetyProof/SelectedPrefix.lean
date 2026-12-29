import Whitefoot.SafetyProof.PrefixInduction
import Whitefoot.OwnProofs.Interface

/-! # Choices along one execution

The sequence records machines, but not which source supplied each edge.
A restriction keeps both functions, including when different executions
end at the same machine. Only indices within the bound are inspected.
-/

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

/-- The ordinal of a turn on a given execution can be recovered from
its machine. This makes no uniqueness claim about histories. -/
theorem oneRun {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {n : Nat}
    (run : RunTo c env ms n) (v : Nat → Frame P → Valuation) :
    ∃ val : Machine P → Frame P → Valuation, ∀ i ≤ n, val (ms i) = v i := by
  classical
  have inc : ∀ i < n, (ms i).taken < (ms (i + 1)).taken := by
    intro i hi
    obtain ⟨s, step⟩ := run.2 i hi
    have earlier : RunTo c env ms i := ⟨run.1, fun j hj => run.2 j (Nat.lt_trans hj hi)⟩
    exact StrandSteps.taken_lt (execution_reaches (PrefixInduction.actual earlier) _ _ (fromStart_last _ _)) step
  have grows : ∀ j ≤ n, ∀ i < j, (ms i).taken < (ms j).taken := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj i hi
      have lt := inc j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact Nat.lt_trans (ih (by omega) i h) lt
      · exact lt
  refine ⟨fun m => v (Classical.epsilon fun j => j ≤ n ∧ ms j = m), ?_⟩
  intro i hi
  have unique : ∀ j, j ≤ n ∧ ms j = ms i → j = i := by
    rintro j ⟨hj, eq⟩
    rcases Nat.lt_trichotomy j i with h | h | h
    · exact False.elim ((Nat.ne_of_lt (grows i hi j h)) (congrArg Machine.taken eq))
    · exact h
    · exact False.elim ((Nat.ne_of_lt (grows j hj i h)) (congrArg Machine.taken eq.symm))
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

namespace Realized

variable {C P T : Type} [Code C P] [DecidableEq T] {R : Realized C P T}
  {ms : Nat → Machine P} {sources : Nat → StepSource} {n k : Nat}

/-- Realization at the strictly earlier turns and across their selected
edges. The last machine has no outgoing obligation yet. -/
structure ArrivedOn (R : Realized C P T) (ms : Nat → Machine P)
    (sources : Nat → StepSource) (n : Nat) : Prop where
  path : SelectedPrefix R.code R.env ms sources n
  checks : R.Static
  constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true
  rows : ∀ i, i < n → R.RealizesAt (ms i)
  edges : ∀ i, i < n → R.Carries (ms i) (sources i) (ms (i + 1))

theorem ArrivedOn.cut (h : R.ArrivedOn ms sources n) (le : k ≤ n) :
    R.ArrivedOn ms sources k :=
  ⟨h.path.cut le, h.checks, h.constants, fun i lt => h.rows i (Nat.lt_of_lt_of_le lt le),
    fun i lt => h.edges i (Nat.lt_of_lt_of_le lt le)⟩

theorem ArrivedOn.extend (h : R.ArrivedOn ms sources n)
    (row : R.RealizesAt (ms n)) (edge : R.Carries (ms n) (sources n) (ms (n + 1)))
    (step : stepAt R.code R.env (ms n) (sources n) = some (ms (n + 1))) :
    R.ArrivedOn ms sources (n + 1) := by
  refine ⟨h.path.extend step, h.checks, h.constants, ?_, ?_⟩
  · intro i lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
    · exact h.rows i earlier
    · exact row
  · intro i lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
    · exact h.edges i earlier
    · exact edge

theorem ArrivedOn.onRun (h : R.ArrivedOn ms sources n) :
    RealizesOn (fun m => ∃ i < n, m = ms i)
      (fun u s v => ∃ i < n, u = ms i ∧ s = sources i ∧ v = ms (i + 1))
      R.code R.env R.tc R.pr R.prog R.nodeOf R.val := by
  apply h.checks.realizes
  · rintro _ ⟨i, hi, rfl⟩
    exact h.rows i hi
  · rintro _ _ _ ⟨i, hi, rfl, rfl, rfl⟩
    exact h.edges i hi

variable {v : Machine P → Frame P → Valuation} {m u : Machine P}

/-- Only the valuation at this turn enters the row, including host results. -/
theorem RealizesAt.replaceValues (h : R.RealizesAt m) (eq : v m = R.val m) :
    ({ R with val := v } : Realized C P T).RealizesAt m := by
  refine ⟨?_, h.walks, ?_⟩
  · change RowsRealizeAt R.code R.env R.tc R.pr R.prog R.nodeOf v m
    unfold RowsRealizeAt
    rw [eq]
    exact h.rows
  · change HostValuesFitAt R.code R.env R.tc R.pr R.prog R.nodeOf v m
    unfold HostValuesFitAt
    rw [eq]
    exact h.values

omit [DecidableEq T] in
theorem replaceAnswers (h : R.AnswersAt m) (eq : v m = R.val m) :
    ({ R with val := v } : Realized C P T).AnswersAt m := by
  change ProvesHoldsAt R.code R.env R.tc R.pr R.nodeOf v m
  unfold ProvesHoldsAt
  rw [eq]
  exact h

theorem replaceCaptures {src : StepSource} (h : R.Carries m src u)
    (first : v m = R.val m) (last : v u = R.val u) :
    ({ R with val := v } : Realized C P T).Carries m src u := by
  change CapturesKeptOn R.code R.env R.tc R.pr R.prog R.nodeOf v m u src
  unfold CapturesKeptOn
  rw [first, last]
  exact h

theorem ArrivedOn.replaceValues (h : R.ArrivedOn ms sources n) (same : ∀ i ≤ n, v (ms i) = R.val (ms i)) :
    ({ R with val := v } : Realized C P T).ArrivedOn ms sources n := by
  have checks := h.checks
  obtain ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,j,k,l,o,p,q,r⟩ := checks
  exact ⟨h.path, ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,j,k,l,o,p,q,r⟩, h.constants,
    fun i lt => (h.rows i lt).replaceValues (same i (Nat.le_of_lt lt)),
    fun i lt => replaceCaptures (R := R) (h.edges i lt) (same i (Nat.le_of_lt lt)) (same _ lt)⟩

theorem replaceAgreement (h : R.AllAgree m) (eq : v m = R.val m) :
    ({ R with val := v } : Realized C P T).AllAgree m := by
  let S := { R with val := v }
  have fixed : S.valuedAt m = R.valuedAt m := by
    simp only [S, valuedAt, eq]
  refine ⟨h.1, fun live s st found => ?_⟩
  have old := h.2 live s st found
  change S.StackAgrees m _ _ _
  unfold StackAgrees at old ⊢
  cases frames : st.frames with
  | nil => trivial
  | cons f rest =>
    rw [frames] at old
    refine ⟨?_, ?_⟩
    · apply (frameAgreesAt_valuedAt (R := S) (m := m) (x := m) (y := m) rfl rfl rfl).mp
      rw [fixed]
      exact (frameAgreesAt_valuedAt (R := R) (m := m) (x := m) (y := m) rfl rfl rfl).mpr old.1
    · apply (suspendedAgree_valuedAt (R := S) (m := m) (x := m) (y := m) rfl rfl _ _ _ (fun _ _ => rfl)).mp
      rw [fixed]
      exact (suspendedAgree_valuedAt (R := R) (m := m) (x := m) (y := m) rfl rfl _ _ _ (fun _ _ => rfl)).mpr old.2

omit [Code C P] in
theorem replaceSharing (h : R.AllShare m) (eq : v m = R.val m) :
    ({ R with val := v } : Realized C P T).AllShare m := by
  intro live s st found f mem
  obtain ⟨fn,j,b,a,G,point,body,state,shared⟩ := h live s st found f mem
  refine ⟨fn,j,b,a,G,point,body,state,?_⟩
  change frameShared R.tc (v m f) m.store (R.rootTy st.frames m.store) b f.act G a
  rw [eq]
  exact shared

end Realized
end Kernel
