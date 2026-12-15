import Whitefoot.Interpreter
import Whitefoot.Confluence

/-!
# Where a fair execution ends

`Fair` (`Interpreter.lean`) reads an unbounded execution `ms` under a schedule
`sched`: each turn the scheduled strand steps if `stepBy` allows it, and a
strand that can step is given its turn or stops being able to. Two facts of
any code connect it with the paths of steps (`Confluence.Path`) that the
kernel can follow:

- `fair_ends_where_bounded`: when no path of steps from the first machine is
  as long as a bound, a fair execution reaches a machine at which no strand
  steps (`Final`) and stays there, and the steps it took up to each turn
  (`takenSteps`) are a path from the first machine to that turn's machine;
- `fair_of_reaches_final`: an execution that follows its schedule and reaches
  a machine at which no strand steps is fair; `fair_firstSteps` reads it of
  the execution that gives each turn to the first strand that can step, so a
  statement over fair executions can be shown to hold of at least one.

A third reads WAIT-2's premise of progress (`ReachesWaits`):
`reachesWaits_of_ended` says that an execution that follows its schedule and
ends meets it, so a statement over such fair executions is backed by the
runtime's progress promise.

Nothing here formalizes a sentence of the specification: it is proof
machinery over L1's machine, which part L14's first case uses for its
progress.
-/

namespace Kernel

variable {C P : Type} [Code C P]

/-- The strands that took a step at the turns before `n`, in turn: the
scheduled strand of each turn at which `stepBy` allowed its step. -/
def takenSteps (c : C) (env : Env) (ms : Nat → Machine P) (sched : Nat → StrandId) :
    Nat → List StrandId
  | 0 => []
  | n + 1 =>
    match stepBy c env (ms n) (sched n) with
    | some _ => takenSteps c env ms sched n ++ [sched n]
    | none => takenSteps c env ms sched n

/-- A monotone sequence of naturals with a bound is constant from some turn
on. -/
theorem eventually_stable (f : Nat → Nat) (B : Nat) (mono : ∀ n, f n ≤ f (n + 1))
    (bound : ∀ n, f n ≤ B) : ∃ N, ∀ n, N ≤ n → f n = f N := by
  have monoLe : ∀ a b, a ≤ b → f a ≤ f b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (mono _)
  have key : ∀ k N0, B - f N0 ≤ k → ∃ N, ∀ n, N ≤ n → f n = f N := by
    intro k
    induction k with
    | zero =>
      intro N0 h
      refine ⟨N0, fun n hn => ?_⟩
      have h1 := monoLe N0 n hn
      have h2 := bound n
      omega
    | succ k ih =>
      intro N0 h
      rcases Classical.em (∀ n, N0 ≤ n → f n = f N0) with hall | hall
      · exact ⟨N0, hall⟩
      · have hex : ∃ n, N0 ≤ n ∧ f n ≠ f N0 := by
          apply Classical.byContradiction
          intro hne
          apply hall
          intro n hn
          apply Classical.byContradiction
          intro hfn
          exact hne ⟨n, hn, hfn⟩
        obtain ⟨n, hn, hfn⟩ := hex
        have h1 := monoLe N0 n hn
        exact ih n (by omega)
  exact key (B - f 0) 0 (Nat.le_refl _)

/-- The steps taken up to each turn are a path from the first machine to
that turn's machine. -/
theorem path_takenSteps (c : C) (env : Env) (ms : Nat → Machine P) (sched : Nat → StrandId)
    (hstep : ∀ n, ms (n + 1) = (stepBy c env (ms n) (sched n)).getD (ms n)) :
    ∀ n, Confluence.Path (stepBy c env) (ms 0) (takenSteps c env ms sched n) (ms n)
  | 0 => Confluence.Path.nil _
  | n + 1 => by
    have ih := path_takenSteps c env ms sched hstep n
    cases h : stepBy c env (ms n) (sched n) with
    | none =>
      have e : ms (n + 1) = ms n := by simp [hstep n, h]
      rw [e]
      simp only [takenSteps, h]
      exact ih
    | some m' =>
      have e : ms (n + 1) = m' := by simp [hstep n, h]
      rw [e]
      simp only [takenSteps, h]
      exact Confluence.Path.append ih (Confluence.Path.cons _ _ _ _ _ h (Confluence.Path.nil _))

/-- A turn adds at most one step. -/
theorem takenSteps_length_le_succ (c : C) (env : Env) (ms : Nat → Machine P)
    (sched : Nat → StrandId) (n : Nat) :
    (takenSteps c env ms sched n).length ≤ (takenSteps c env ms sched (n + 1)).length := by
  cases h : stepBy c env (ms n) (sched n) <;> simp [takenSteps, h]

/-- A turn at which the scheduled strand steps adds its step. -/
theorem takenSteps_length_step (c : C) (env : Env) (ms : Nat → Machine P)
    (sched : Nat → StrandId) (n : Nat) (h : (stepBy c env (ms n) (sched n)).isSome = true) :
    (takenSteps c env ms sched (n + 1)).length = (takenSteps c env ms sched n).length + 1 := by
  cases h' : stepBy c env (ms n) (sched n) with
  | none => simp [h'] at h
  | some _ => simp [takenSteps, h']

/-- An execution that follows its schedule stays at a machine at which no
strand steps once it is there. -/
theorem stays_of_final {c : C} {env : Env} {ms : Nat → Machine P} {sched : Nat → StrandId}
    {N : Nat} (hstep : ∀ n, ms (n + 1) = (stepBy c env (ms n) (sched n)).getD (ms n))
    (hN : Final c env (ms N)) : ∀ n, N ≤ n → ms n = ms N := by
  intro n hn
  induction hn with
  | refl => rfl
  | @step k _ ih =>
    show ms (k + 1) = ms N
    have e := hN (sched k)
    rw [← ih] at e
    rw [hstep k, e]
    exact ih

/-- A machine whose execution has ended is one at which no strand steps. -/
theorem final_of_ended {c : C} {env : Env} {m : Machine P} (h : m.ended.isSome = true) :
    Final c env m := by
  intro s
  unfold stepBy stepStrand
  cases he : m.ended with
  | none => simp [he] at h
  | some _ => simp

/-- An execution that follows its schedule and has ended at some turn meets
WAIT-2's premise (`ReachesWaits`), whatever exhaustion it is read with: from
that turn on it stays at the ended machine. -/
theorem reachesWaits_of_ended {c : C} {env env' : Env} {ms : Nat → Machine P}
    {sched : Nat → StrandId} (hstep : ∀ n, ms (n + 1) = (stepBy c env (ms n) (sched n)).getD (ms n))
    {N : Nat} (hN : (ms N).ended.isSome = true) : ReachesWaits env' ms := by
  have stays := stays_of_final hstep (final_of_ended (c := c) (env := env) hN)
  intro n s _ _
  refine ⟨max n N, Nat.le_max_left n N, Or.inl ?_⟩
  rw [stays (max n N) (Nat.le_max_right n N)]
  exact hN

/-- A fair execution whose paths of steps from its first machine are all
shorter than `B` reaches a machine at which no strand steps and stays there,
and the steps it took up to each turn are a path from its first machine to
that turn's machine. -/
theorem fair_ends_where_bounded {c : C} {env : Env} {ms : Nat → Machine P}
    {sched : Nat → StrandId} (B : Nat)
    (hb : ∀ w m', Confluence.Path (stepBy c env) (ms 0) w m' → w.length < B)
    (hf : Fair c env ms sched) :
    ∃ N, Final c env (ms N) ∧ (∀ n, N ≤ n → ms n = ms N) ∧
      ∀ n, Confluence.Path (stepBy c env) (ms 0) (takenSteps c env ms sched n) (ms n) := by
  obtain ⟨hstep, hfair⟩ := hf
  have hpath := path_takenSteps c env ms sched hstep
  obtain ⟨N, hN⟩ := eventually_stable (fun n => (takenSteps c env ms sched n).length) B
    (fun n => takenSteps_length_le_succ c env ms sched n)
    (fun n => Nat.le_of_lt (hb _ _ (hpath n)))
  have noStep : ∀ n, N ≤ n → stepBy c env (ms n) (sched n) = none := by
    intro n hn
    cases h : stepBy c env (ms n) (sched n) with
    | none => rfl
    | some _ =>
      have e1 : (takenSteps c env ms sched n).length = (takenSteps c env ms sched N).length :=
        hN n hn
      have e2 : (takenSteps c env ms sched (n + 1)).length = (takenSteps c env ms sched N).length :=
        hN (n + 1) (Nat.le_succ_of_le hn)
      have e3 := takenSteps_length_step c env ms sched n (by simp [h])
      exfalso
      omega
  have stays : ∀ n, N ≤ n → ms n = ms N := by
    intro n hn
    induction hn with
    | refl => rfl
    | @step k hk ih =>
      show ms (k + 1) = ms N
      rw [hstep k, noStep k hk]
      exact ih
  refine ⟨N, ?_, stays, hpath⟩
  intro s
  cases h : stepBy c env (ms N) s with
  | none => rfl
  | some _ =>
    exfalso
    obtain ⟨k, hk, hor⟩ := hfair N s (by simp [h])
    rw [stays k hk] at hor
    rcases hor with ⟨hs, _⟩ | hnone
    · have hn := noStep k hk
      rw [stays k hk, hs, h] at hn
      simp at hn
    · simp [h] at hnone

/-- An execution that follows its schedule and reaches a machine at which no
strand steps is fair: from there no strand can step, so each strand that
could is unable to by that turn. -/
theorem fair_of_reaches_final {c : C} {env : Env} {ms : Nat → Machine P}
    {sched : Nat → StrandId} {N : Nat}
    (hstep : ∀ n, ms (n + 1) = (stepBy c env (ms n) (sched n)).getD (ms n))
    (hN : Final c env (ms N)) : Fair c env ms sched := by
  have stays := stays_of_final hstep hN
  refine ⟨hstep, fun n s _ => ⟨max n N, Nat.le_max_left n N, Or.inr ?_⟩⟩
  have hnone : (stepBy c env (ms N) s).isNone = true := by simp [hN s]
  rw [stays (max n N) (Nat.le_max_right n N)]
  exact hnone

/-- A strand a machine does not have takes no step. -/
theorem stepBy_none_of_absent {c : C} {env : Env} {m : Machine P} {s : StrandId}
    (hs : m.strand? s = none) : stepBy c env m s = none := by
  unfold stepBy stepStrand
  cases m.ended <;> simp [hs]

/-- A machine at which no strand it has takes a step is one at which no strand
steps. -/
theorem final_of_all_isNone {c : C} {env : Env} {m : Machine P}
    (h : (m.strands.all fun st => (stepBy c env m st.id).isNone) = true) : Final c env m := by
  intro s
  cases hs : m.strand? s with
  | none => exact stepBy_none_of_absent hs
  | some st =>
    have hf : m.strands.find? (·.id == s) = some st := hs
    have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hf
    have hid : st.id = s := by simpa using List.find?_some hf
    have hall := List.all_eq_true.mp h st hmem
    simp only [hid] at hall
    simpa using hall

/-- The first strand of `m` whose step `stepBy` allows, else the root
context. -/
def firstStepper (c : C) (env : Env) (m : Machine P) : StrandId :=
  match m.strands.find? (fun st => (stepBy c env m st.id).isSome) with
  | some st => st.id
  | none => []

/-- The machine after a turn that gives the first strand that can step its
step. -/
def stepFirst (c : C) (env : Env) (m : Machine P) : Machine P :=
  (stepBy c env m (firstStepper c env m)).getD m

/-- The machine after `n` such turns from `m`; it stays where no strand
steps. -/
def firstSteps (c : C) (env : Env) : Nat → Machine P → Machine P
  | 0, m => m
  | n + 1, m =>
    match stepBy c env m (firstStepper c env m) with
    | some m' => firstSteps c env n m'
    | none => m

/-- The machine after `n` turns of `firstSteps` is one an execution from `m`
reaches. -/
theorem reaches_firstSteps (c : C) (env : Env) :
    ∀ (n : Nat) (m : Machine P), Reaches c env m (firstSteps c env n m)
  | 0, m => Reaches.refl m
  | n + 1, m => by
    cases h : stepBy c env m (firstStepper c env m) with
    | none =>
      rw [show firstSteps c env (n + 1) m = m by simp [firstSteps, h]]
      exact Reaches.refl m
    | some m' =>
      rw [show firstSteps c env (n + 1) m = firstSteps c env n m' by simp [firstSteps, h]]
      exact Reaches.step m m' _ _ h (reaches_firstSteps c env n m')

/-- Each turn of `firstSteps` is a turn of `stepFirst` after the turns before
it. -/
theorem firstSteps_succ (c : C) (env : Env) (n : Nat) :
    ∀ m : Machine P, firstSteps c env (n + 1) m = stepFirst c env (firstSteps c env n m) := by
  induction n with
  | zero =>
    intro m
    cases h : stepBy c env m (firstStepper c env m) <;> simp [firstSteps, stepFirst, h]
  | succ n ih =>
    intro m
    cases h : stepBy c env m (firstStepper c env m) with
    | none =>
      have e1 : firstSteps c env (n + 1 + 1) m = m := by simp [firstSteps, h]
      have e2 : firstSteps c env (n + 1) m = m := by simp [firstSteps, h]
      rw [e1, e2]
      simp [stepFirst, h]
    | some m' =>
      have e1 : firstSteps c env (n + 1 + 1) m = firstSteps c env (n + 1) m' := by
        simp [firstSteps, h]
      have e2 : firstSteps c env (n + 1) m = firstSteps c env n m' := by simp [firstSteps, h]
      rw [e1, e2]
      exact ih m'

/-- The execution that gives each turn to the first strand that can step is
fair once it reaches a machine at which no strand steps. -/
theorem fair_firstSteps (c : C) (env : Env) (m : Machine P) (N : Nat)
    (hN : Final c env (firstSteps c env N m)) :
    Fair c env (fun n => firstSteps c env n m) (fun n => firstStepper c env (firstSteps c env n m)) :=
  fair_of_reaches_final (N := N) (fun n => firstSteps_succ c env n m) hN

end Kernel
