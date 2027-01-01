module

public import Whitefoot.Statements
public import Whitefoot.FairEnd

/-!
# The walk of every interleaving, and what a true walk proves

`walk` takes every step each source of a machine has, a strand or one of the
host's steps (`stepSources`), from each machine it reaches, up to a number of
steps. At each machine it applies a test the
caller gives (`node`); along each sequence of steps it carries a value the
caller updates at each step (`carry`); at each machine where no source has a
step it tests that value and the machine (`leaf`). It is a `Bool` the kernel
can evaluate (`decide +kernel`) for one code and one environment.

A true walk proves, of every execution from its machine: every machine it
reaches passes `node` (`walk_reaches`); every sequence of steps that ends
where no source has a step passes `leaf` with the value carried along it
(`walk_final`); every sequence of steps is shorter than the walk's number of
steps (`walk_bound`); from every machine it reaches some sequence of
steps ends where no source has a step (`walk_ends`); and every fair execution
(`Fair`) reaches a machine where no source has a step and stays there, which
passes `leaf` with the value carried along the steps the execution took
(`walk_fair`).

A walk runs under one environment. `envFree` tests that no strand's next
step reads the environment beyond its orders and its exhaustion, and no
strand waits for a host outcome. Under `Env.unordered`, a strand of a machine
that passes it takes the same step under every environment
(`stepStrand_envFree`), and the empty environment, which names no
termination, allows each step another environment allows (`stepBy_empty`):
another environment may only stop a step at the place of its termination.
So a walk under the empty environment whose `node` includes `envFree` covers
every execution under every other environment but for a last step, the
host's termination (`reaches_empty`, `WalkSafe.lean`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for part L14's first case and for part L12.
-/

@[expose] public section


namespace Kernel

variable {C P α : Type} [Code C P]

/-- The sources of a step at `m`: each strand's own step, the host's
production of each strand's outcome, and the host's termination. -/
def stepSources (m : Machine P) : List StepSource :=
  m.strands.map (fun st => .strand st.id) ++ m.strands.map (fun st => .host st.id) ++ [.terminate]

/-- The machines one step of a source of `m` gives, in the order of
`stepSources`. -/
def nextMachines (c : C) (env : Env) (m : Machine P) : List (Machine P) :=
  (stepSources m).filterMap (stepAt c env m)

/-- Each step of a strand of machine `m` the inputs allow, with the
strand. -/
def strandSteps (c : C) (env : Env) (m : Machine P) : List (StrandId × Machine P) :=
  m.strands.filterMap fun st => (stepBy c env m st.id).map (st.id, ·)

/-- Whether every machine reached from `m` in fewer than `n` steps passes
`node`, every machine reached where no strand has a step passes `leaf` with
the value `carry` gave along the way from `a`, and no sequence of steps from
`m` takes `n` steps. -/
def walk (c : C) (env : Env) (node : Machine P → Bool) (carry : α → Machine P → α)
    (leaf : α → Machine P → Bool) : Nat → α → Machine P → Bool
  | 0, _, _ => false
  | n + 1, a, m =>
    node m &&
      if (nextMachines c env m).isEmpty then leaf a m
      else (nextMachines c env m).all fun m' => walk c env node carry leaf n (carry a m') m'

/-- The value carried along the steps of the sources `w` from `m`, from `a`. -/
def carryAlong (c : C) (env : Env) (carry : α → Machine P → α) :
    α → Machine P → List StepSource → α
  | a, _, [] => a
  | a, m, s :: w =>
    match stepAt c env m s with
    | some m' => carryAlong c env carry (carry a m') m' w
    | none => a

/-- Whether a control reads the environment beyond its orders and
exhaustion: an overlap site reads the implementation's choice, a host call
completing at once its outcome and what the host writes, and an input its
value. A host call that waits reads none of them, and is counted with them. -/
def Control.readsEnv : Control P → Bool
  | .overlap _ _ _ => true
  | .host _ _ _ _ _ _ => true
  | .input _ _ => true
  | _ => false

/-- Whether the row at the running frame of `st` ends with a control that
reads the environment. -/
def rowReadsEnv (c : C) (m : Machine P) (st : Strand P) : Bool :=
  match st.frames with
  | [] => false
  | f :: _ =>
    match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | .ok _ _ ctl => ctl.readsEnv
    | .stuck _ => false

/-- Whether strand `s`'s next step, or the host's production of its outcome,
reads the environment beyond its orders and exhaustion: it is at a host call,
whose outcome the host produces, or the row it executes ends with an overlap
site, a host call or an input. -/
def readsEnv (c : C) (m : Machine P) (s : StrandId) : Bool :=
  m.ended.isNone &&
    match m.strand? s with
    | none => false
    | some st =>
      !st.completed &&
        match st.mode with
        | .host _ _ _ _ _ => true
        | .run => st.pending.isEmpty && rowReadsEnv c m st
        | _ => false

/-- Whether no strand of the machine reads the environment in its next step. -/
def envFree (c : C) (m : Machine P) : Bool :=
  m.strands.all fun st => !readsEnv c m st.id

variable {c : C} {env : Env} {node : Machine P → Bool} {carry : α → Machine P → α}
  {leaf : α → Machine P → Bool}

/-! ## The steps a walk takes -/

theorem walk_zero {a : α} {m : Machine P} : walk c env node carry leaf 0 a m = false := rfl

theorem walk_succ {n : Nat} {a : α} {m : Machine P} :
    walk c env node carry leaf (n + 1) a m =
      (node m &&
        if (nextMachines c env m).isEmpty then leaf a m
        else (nextMachines c env m).all fun m' => walk c env node carry leaf n (carry a m') m') :=
  rfl

/-- A true walk stays true under a map of the value it carries, where the map
follows each update and the test at an end gives the test of the image. So one
walk that carries several values at once gives a walk for each. -/
theorem walk_map {β : Type} {φ : α → β} {carry' : β → Machine P → β} {leaf' : β → Machine P → Bool}
    (follows : ∀ a m, φ (carry a m) = carry' (φ a) m)
    (ends : ∀ a m, leaf a m = true → leaf' (φ a) m = true) :
    ∀ (n : Nat) (a : α) (m : Machine P), walk c env node carry leaf n a m = true →
      walk c env node carry' leaf' n (φ a) m = true
  | 0, _, _, h => by simp [walk_zero] at h
  | n + 1, a, m, h => by
    rw [walk_succ] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have rest := h.2
    split at rest
    · rename_i last
      rw [ite_eq_left last]
      exact ends a m rest
    · rename_i more
      rw [ite_eq_right more]
      refine List.all_eq_true.mpr fun m' mem => ?_
      show walk c env node carry' leaf' n (carry' (φ a) m') m' = true
      rw [← follows]
      exact walk_map follows ends n _ m' (List.all_eq_true.mp rest m' mem)

theorem carryAlong_cons {a : α} {m m' : Machine P} {s : StepSource} {w : List StepSource}
    (hs : stepAt c env m s = some m') :
    carryAlong c env carry a m (s :: w) = carryAlong c env carry (carry a m') m' w := by
  simp [carryAlong, hs]

/-- The value carried along two sequences of steps, one after the other. -/
theorem carryAlong_append {a : α} {m m' : Machine P} {w w' : List StepSource}
    (hp : Confluence.Path (stepAt c env) m w m') :
    carryAlong c env carry a m (w ++ w') = carryAlong c env carry (carryAlong c env carry a m w) m' w' := by
  induction hp generalizing a with
  | nil x => rfl
  | cons x x₁ y src w hs rest ih =>
    rw [List.cons_append, carryAlong_cons hs, carryAlong_cons hs]
    exact ih

/-- A strand that steps is a strand of the machine. -/
theorem strand_of_stepBy {m m' : Machine P} {s : StrandId} (h : stepBy c env m s = some m') :
    ∃ st ∈ m.strands, st.id = s := by
  cases hs : m.strand? s with
  | none =>
    rw [stepBy_none_of_absent hs] at h
    cases h
  | some st =>
    have hf : m.strands.find? (·.id == s) = some st := hs
    exact ⟨st, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

theorem mem_strandSteps {m x : Machine P} {s : StrandId} (h : stepBy c env m s = some x) :
    (s, x) ∈ strandSteps c env m := by
  obtain ⟨st, hst, hid⟩ := strand_of_stepBy h
  exact List.mem_filterMap.mpr ⟨st, hst, by simp [hid, h]⟩

/-- A source that steps is one of the machine's sources. -/
theorem source_of_stepAt {m m' : Machine P} {src : StepSource} (h : stepAt c env m src = some m') :
    src ∈ stepSources m := by
  unfold stepSources
  cases src with
  | strand s =>
    simp only [stepAt] at h
    obtain ⟨st, hst, hid⟩ := strand_of_stepBy (c := c) (env := env) h
    subst hid
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨st, hst, rfl⟩))
  | host s =>
    simp only [stepAt] at h
    split at h
    · unfold produceStep at h
      split at h
      · cases h
      · rename_i st hs
        have hf : m.strands.find? (·.id == s) = some st := hs
        have hid : st.id = s := by simpa using List.find?_some hf
        subst hid
        exact List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨st, List.mem_of_find?_eq_some hf, rfl⟩))
    · cases h
  | terminate => exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

theorem mem_nextMachines {m m' : Machine P} {s : StepSource} (h : stepAt c env m s = some m') :
    m' ∈ nextMachines c env m :=
  List.mem_filterMap.mpr ⟨s, source_of_stepAt h, h⟩

theorem final_of_nextMachines {m : Machine P} (h : nextMachines c env m = []) : Final c env m := by
  intro s
  cases hs : stepAt c env m s with
  | none => rfl
  | some m' =>
    have hm := mem_nextMachines hs
    rw [h] at hm
    simp at hm

theorem nextMachines_of_final {m : Machine P} (h : Final c env m) : nextMachines c env m = [] := by
  cases hn : nextMachines c env m with
  | nil => rfl
  | cons x xs =>
    have hx : x ∈ (stepSources m).filterMap (stepAt c env m) := by
      show x ∈ nextMachines c env m
      rw [hn]
      simp
    obtain ⟨src, _, hst⟩ := List.mem_filterMap.mp hx
    rw [h src] at hst
    cases hst

theorem walk_succ_of_final {n : Nat} {a : α} {m : Machine P} (h : Final c env m) :
    walk c env node carry leaf (n + 1) a m = (node m && leaf a m) := by
  (rw [walk_succ, nextMachines_of_final h]) <;> rfl

theorem walk_succ_of_step {n : Nat} {a : α} {m m' : Machine P} {s : StepSource}
    (h : stepAt c env m s = some m') :
    walk c env node carry leaf (n + 1) a m =
      (node m && (nextMachines c env m).all fun m' => walk c env node carry leaf n (carry a m') m') := by
  obtain ⟨x, xs, hx⟩ : ∃ x xs, nextMachines c env m = x :: xs := by
    cases hn : nextMachines c env m with
    | nil =>
      have hm := mem_nextMachines h
      rw [hn] at hm
      simp at hm
    | cons x xs => exact ⟨x, xs, rfl⟩
  (rw [walk_succ, hx]) <;> rfl

/-- A true walk is true from each machine one step reaches, with one step
less. -/
theorem walk_step {n : Nat} {a : α} {m m' : Machine P} {s : StepSource}
    (h : walk c env node carry leaf (n + 1) a m = true) (hs : stepAt c env m s = some m') :
    walk c env node carry leaf n (carry a m') m' = true := by
  rw [walk_succ_of_step hs] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 m' (mem_nextMachines hs)

/-- A true walk is true at the end of each sequence of steps from its
machine, with the value carried along it and as many steps less. -/
theorem walk_path {n : Nat} {a : α} {m m' : Machine P} {w : List StepSource}
    (h : walk c env node carry leaf n a m = true) (hp : Confluence.Path (stepAt c env) m w m') :
    w.length < n ∧ walk c env node carry leaf (n - w.length) (carryAlong c env carry a m w) m' = true := by
  induction w generalizing n a m with
  | nil =>
    cases hp
    cases n with
    | zero => rw [walk_zero] at h; cases h
    | succ k => exact ⟨Nat.succ_pos k, by simpa [carryAlong] using h⟩
  | cons s w ih =>
    obtain ⟨m₁, hs, hp'⟩ := Confluence.Path.uncons hp
    cases n with
    | zero => rw [walk_zero] at h; cases h
    | succ k =>
      obtain ⟨hlt, hw⟩ := ih (n := k) (a := carry a m₁) (m := m₁) (walk_step h hs) hp'
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      rw [carryAlong_cons hs, List.length_cons, Nat.add_sub_add_right]
      exact hw

/-- `Reaches` is a sequence of steps. -/
theorem reaches_iff_path {m m' : Machine P} :
    Reaches c env m m' ↔ ∃ w, Confluence.Path (stepAt c env) m w m' := by
  constructor
  · intro h
    induction h with
    | refl m => exact ⟨[], Confluence.Path.nil m⟩
    | step m m₁ m₂ s hs _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨s :: w, Confluence.Path.cons m m₁ m₂ s w hs hw⟩
  · rintro ⟨w, hw⟩
    induction hw with
    | nil m => exact Reaches.refl m
    | cons m m₁ m₂ s w hs _ ih => exact Reaches.step m m₁ m₂ s hs ih

/-- Two true walks of the same steps give the walk that tests at each machine
what their tests give together and carries the second's value. So a long walk
can be decided in parts, each with the memory of its own tests. -/
theorem walk_join {β : Type} {node₁ node₂ : Machine P → Bool} {carry₁ : β → Machine P → β}
    {leaf₁ : β → Machine P → Bool} (tests : ∀ m, node₁ m = true → node₂ m = true → node m = true) :
    ∀ (n : Nat) (b : β) (a : α) (m : Machine P), walk c env node₁ carry₁ leaf₁ n b m = true →
      walk c env node₂ carry leaf n a m = true → walk c env node carry leaf n a m = true
  | 0, _, _, _, _, h => by simp [walk_zero] at h
  | n + 1, b, a, m, h₁, h₂ => by
    rw [walk_succ] at h₁ h₂ ⊢
    simp only [Bool.and_eq_true] at h₁ h₂ ⊢
    refine ⟨tests m h₁.1 h₂.1, ?_⟩
    have rest₁ := h₁.2
    have rest₂ := h₂.2
    split at rest₂
    · rename_i last
      rw [ite_eq_left last]
      exact rest₂
    · rename_i more
      rw [ite_eq_right more] at rest₁ ⊢
      exact List.all_eq_true.mpr fun m' mem => walk_join tests n _ _ m'
        (List.all_eq_true.mp rest₁ m' mem) (List.all_eq_true.mp rest₂ m' mem)

/-! ## What a true walk proves -/

/-- Every machine a true walk's machine reaches passes `node`. -/
theorem walk_reaches {n : Nat} {a : α} {m m' : Machine P}
    (h : walk c env node carry leaf n a m = true) (hr : Reaches c env m m') : node m' = true := by
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr
  obtain ⟨hlt, hw⟩ := walk_path h hp
  obtain ⟨k, hk⟩ : ∃ k, n - w.length = k + 1 := ⟨n - w.length - 1, by omega⟩
  rw [hk, walk_succ] at hw
  simp only [Bool.and_eq_true] at hw
  exact hw.1

/-- Every sequence of steps from a true walk's machine that ends where no
source has a step passes `leaf` with the value carried along it. -/
theorem walk_final {n : Nat} {a : α} {m m' : Machine P} {w : List StepSource}
    (h : walk c env node carry leaf n a m = true) (hp : Confluence.Path (stepAt c env) m w m')
    (hf : Final c env m') : leaf (carryAlong c env carry a m w) m' = true := by
  obtain ⟨hlt, hw⟩ := walk_path h hp
  obtain ⟨k, hk⟩ : ∃ k, n - w.length = k + 1 := ⟨n - w.length - 1, by omega⟩
  rw [hk, walk_succ_of_final hf] at hw
  simp only [Bool.and_eq_true] at hw
  exact hw.2

/-- Every sequence of steps from a true walk's machine is shorter than the
walk's number of steps. -/
theorem walk_bound {n : Nat} {a : α} {m m' : Machine P} {w : List StepSource}
    (h : walk c env node carry leaf n a m = true) (hp : Confluence.Path (stepAt c env) m w m') :
    w.length < n :=
  (walk_path h hp).1

theorem walk_ends_from :
    ∀ (n : Nat) (a : α) (m : Machine P), walk c env node carry leaf n a m = true →
      ∃ m', Reaches c env m m' ∧ Final c env m'
  | 0, _, _, h => by rw [walk_zero] at h; cases h
  | k + 1, a, m, h => by
    cases hn : nextMachines c env m with
    | nil => exact ⟨m, Reaches.refl m, final_of_nextMachines hn⟩
    | cons x xs =>
      have hx : x ∈ (stepSources m).filterMap (stepAt c env m) := by
        show x ∈ nextMachines c env m
        rw [hn]
        simp
      obtain ⟨src, _, hs⟩ := List.mem_filterMap.mp hx
      obtain ⟨m', hr, hf⟩ := walk_ends_from k (carry a x) x (walk_step h hs)
      exact ⟨m', Reaches.step m x m' src hs hr, hf⟩

/-- From every machine a true walk's machine reaches, some sequence of steps
ends where no source has a step. -/
theorem walk_ends {n : Nat} {a : α} {m m' : Machine P}
    (h : walk c env node carry leaf n a m = true) (hr : Reaches c env m m') :
    ∃ m'', Reaches c env m' m'' ∧ Final c env m'' := by
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr
  exact walk_ends_from _ _ _ (walk_path h hp).2

/-- Where every sequence of steps from `m₀` is shorter than `B`, from every
machine a sequence of steps from `m₀` reaches, some sequence of steps ends
where no source has a step. -/
theorem ends_of_bounded {B : Nat} {m₀ : Machine P}
    (hb : ∀ w m', Confluence.Path (stepAt c env) m₀ w m' → w.length < B) :
    ∀ (k : Nat) (w : List StepSource) (m : Machine P), B - w.length ≤ k →
      Confluence.Path (stepAt c env) m₀ w m → ∃ m', Reaches c env m m' ∧ Final c env m' := by
  intro k
  induction k with
  | zero =>
    intro w m hk hp
    have := hb w m hp
    omega
  | succ k ih =>
    intro w m hk hp
    rcases Classical.em (Final c env m) with hf | hf
    · exact ⟨m, Reaches.refl m, hf⟩
    · have hsrc : ∃ src, (stepAt c env m src).isSome = true := by
        apply Classical.byContradiction
        intro hn
        apply hf
        intro src
        cases hs : stepAt c env m src with
        | none => rfl
        | some y => exact (hn ⟨src, by simp [hs]⟩).elim
      obtain ⟨src, hsome⟩ := hsrc
      obtain ⟨m₁, hm₁⟩ := Option.isSome_iff_exists.mp hsome
      have hp₁ := Confluence.Path.append hp (Confluence.Path.cons _ _ _ _ _ hm₁ (Confluence.Path.nil _))
      have hlt := hb _ _ hp₁
      obtain ⟨m', hr, hf'⟩ := ih (w ++ [src]) m₁
        (by simp only [List.length_append, List.length_singleton] at hlt ⊢; omega) hp₁
      exact ⟨m', Reaches.step m m₁ m' src hm₁ hr, hf'⟩

/-! ## What a true walk proves of a fair execution -/

/-- The value carried along a sequence of steps and one step more is the
value at its end carried to the machine that step gives. -/
theorem carryAlong_append_step {s : StepSource} {m'' : Machine P} :
    ∀ {w : List StepSource} {a : α} {m m' : Machine P},
      Confluence.Path (stepAt c env) m w m' → stepAt c env m' s = some m'' →
      carryAlong c env carry a m (w ++ [s]) = carry (carryAlong c env carry a m w) m''
  | w, a, m, m', hp, hs => by
    rw [carryAlong_append hp, carryAlong_cons hs]
    rfl

/-- At each turn of an execution that follows its schedule, the value carried
along the steps it took stays, or is carried to that turn's machine. -/
theorem carryAlong_takenSteps_succ {ms : Nat → Machine P} {sched : Nat → StepSource} {a : α}
    (hstep : ∀ n, ms (n + 1) = (stepAt c env (ms n) (sched n)).getD (ms n)) (n : Nat) :
    carryAlong c env carry a (ms 0) (takenSteps c env ms sched (n + 1)) =
        carryAlong c env carry a (ms 0) (takenSteps c env ms sched n) ∨
      carryAlong c env carry a (ms 0) (takenSteps c env ms sched (n + 1)) =
        carry (carryAlong c env carry a (ms 0) (takenSteps c env ms sched n)) (ms (n + 1)) := by
  cases h : stepAt c env (ms n) (sched n) with
  | none =>
    left
    simp only [takenSteps, h]
  | some m' =>
    right
    have e : ms (n + 1) = m' := by simp [hstep n, h]
    simp only [takenSteps, h]
    rw [e]
    exact carryAlong_append_step (path_takenSteps c env ms sched hstep n) h

/-- Two sequences of the same steps from one machine end at one machine. -/
theorem path_unique {M L : Type} {step : M → L → Option M} :
    ∀ {m x y : M} {w : List L}, Confluence.Path step m w x → Confluence.Path step m w y → x = y := by
  intro m x y w hx hy
  induction hx generalizing y with
  | nil m => cases hy; rfl
  | cons m m₁ x a w h₁ _ ih =>
    obtain ⟨m₂, h₂, hy'⟩ := Confluence.Path.uncons hy
    rw [h₁] at h₂
    cases h₂
    exact @ih _ hy'

/-- The value carried under an environment `env'` along the steps an
execution under `env` took stays at each turn, or is carried to that turn's
machine, where those steps are, turn by turn, a sequence of steps under
`env'`. -/
theorem carryAlong_takenSteps_other {env' : Env} {ms : Nat → Machine P} {sched : Nat → StepSource}
    {a : α}
    (hp : ∀ n, Confluence.Path (stepAt c env') (ms 0) (takenSteps c env ms sched n) (ms n)) (n : Nat) :
    carryAlong c env' carry a (ms 0) (takenSteps c env ms sched (n + 1)) =
        carryAlong c env' carry a (ms 0) (takenSteps c env ms sched n) ∨
      carryAlong c env' carry a (ms 0) (takenSteps c env ms sched (n + 1)) =
        carry (carryAlong c env' carry a (ms 0) (takenSteps c env ms sched n)) (ms (n + 1)) := by
  cases h : stepAt c env (ms n) (sched n) with
  | none =>
    left
    simp only [takenSteps, h]
  | some m' =>
    right
    have hpn := hp (n + 1)
    simp only [takenSteps, h] at hpn ⊢
    obtain ⟨z, hz, hlast⟩ := Confluence.Path.split _ _ _ _ hpn
    rw [path_unique hz (hp n)] at hlast
    obtain ⟨m₁, hs1, hnil⟩ := Confluence.Path.uncons hlast
    cases hnil
    exact carryAlong_append_step (hp n) hs1

/-- A fair execution from a true walk's machine reaches a machine where no
source has a step and stays there, and that machine passes `leaf` with the
value carried along the steps the execution took to it. -/
theorem walk_fair {n : Nat} {a : α} {ms : Nat → Machine P} {sched : Nat → StepSource}
    (h : walk c env node carry leaf n a (ms 0) = true) (hf : Fair c env ms sched) :
    ∃ N, Final c env (ms N) ∧ (∀ k, N ≤ k → ms k = ms N) ∧
      leaf (carryAlong c env carry a (ms 0) (takenSteps c env ms sched N)) (ms N) = true := by
  obtain ⟨N, hN, hstay, hpath⟩ :=
    fair_ends_where_bounded (ms := ms) n (fun _ _ hp => walk_bound h hp) hf
  exact ⟨N, hN, hstay, walk_final h (hpath N) hN⟩

/-! ## Every environment -/

theorem exhausted_unordered {e : Env} {m : Machine P} : m.exhausted e.unordered = false := by
  simp [Machine.exhausted, Env.unordered, Exhaust.never]

theorem applyControl_env {e₁ e₂ : Env} {m : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {ctl : Control P} {accs : List Access} {eff : List Effect}
    (order : e₁.inputs.sharedOrder = e₂.inputs.sharedOrder) (h : ctl.readsEnv = false) :
    applyControl e₁ m st f callers ctl accs eff = applyControl e₂ m st f callers ctl accs eff := by
  cases ctl <;> first | rfl | (simp [Control.readsEnv] at h; done) | simp only [applyControl, order]

theorem rowStep_env {e₁ e₂ : Env} {m : Machine P} {st : Strand P}
    (order : e₁.inputs.sharedOrder = e₂.inputs.sharedOrder) (h : rowReadsEnv c m st = false) : rowStep c e₁ m st = rowStep c e₂ m st := by
  cases hf : st.frames with
  | nil => simp [rowStep, hf]
  | cons f callers =>
    cases hr : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | stuck _ => simp [rowStep, hf, hr]
    | ok store evs ctl =>
      have hctl : ctl.readsEnv = false := by simpa [rowReadsEnv, hf, hr] using h
      simp only [rowStep, hf, hr]
      exact applyControl_env order hctl

/-- With every order open, a strand whose next step reads the environment
beyond its orders and exhaustion in no way takes the same step under every
environment. -/
theorem stepStrand_unordered {env₁ env₂ : Env} {m : Machine P} {s : StrandId}
    (h : readsEnv c m s = false) :
    stepStrand c env₁.unordered m s = stepStrand c env₂.unordered m s := by
  cases he : m.ended with
  | some _ => simp [stepStrand, he]
  | none =>
    cases hst : m.strand? s with
    | none => simp [stepStrand, he, hst]
    | some st =>
      cases hc : st.completed with
      | true => simp [stepStrand, he, hst, hc]
      | false =>
        cases hp : st.pending with
        | cons _ _ => simp [stepStrand, he, hst, hc, hp, exhausted_unordered]
        | nil =>
          cases hm : st.mode with
          | run =>
            have hrow : rowReadsEnv c m st = false := by
              simpa [readsEnv, he, hst, hc, hp, hm] using h
            simp only [stepStrand, he, hst, hc, hp, hm, exhausted_unordered, Bool.false_eq_true,
              ite_false]
            exact rowStep_env rfl hrow
          | joining _ _ _ => simp [stepStrand, he, hst, hc, hp, hm, exhausted_unordered]
          | host _ _ _ _ _ => simp [readsEnv, he, hst, hc, hm] at h
          | atomic _ _ _ _ => simp [stepStrand, he, hst, hc, hp, hm, exhausted_unordered]

theorem readsEnv_of_envFree {m : Machine P} {st : Strand P} (h : envFree c m = true)
    (hst : st ∈ m.strands) : readsEnv c m st.id = false := by
  have := List.all_eq_true.mp h st hst
  simpa using this

/-- No strand of a machine that passes `envFree` reads the environment in
its next step; a strand the machine does not have reads nothing. -/
theorem readsEnv_free {m : Machine P} (h : envFree c m = true) (s : StrandId) :
    readsEnv c m s = false := by
  cases hs : m.strand? s with
  | none => simp [readsEnv, hs]
  | some st =>
    have hf : m.strands.find? (·.id == s) = some st := hs
    have hid : st.id = s := by simpa using List.find?_some hf
    rw [← hid]
    exact readsEnv_of_envFree h (List.mem_of_find?_eq_some hf)

/-- With every order open, no strand of a machine that passes `envFree`
takes a step that differs between two environments; a strand the machine
does not have takes none under either. -/
theorem stepStrand_envFree {env₁ env₂ : Env} {m : Machine P} (h : envFree c m = true)
    (s : StrandId) : stepStrand c env₁.unordered m s = stepStrand c env₂.unordered m s :=
  stepStrand_unordered (readsEnv_free h s)

theorem unordered_hostOrder (env : Env) : env.unordered.inputs.hostOrder = [] := rfl
theorem unordered_sharedOrder (env : Env) : env.unordered.inputs.sharedOrder = [] := rfl
theorem unordered_handleEndOrder (env : Env) (o : ObjId) : env.unordered.inputs.handleEndOrder o = [] := rfl
theorem unordered_firstEnd (env : Env) : env.unordered.inputs.firstEnd = [] := rfl
theorem terminatesBy_unordered (env : Env) (n : Nat) : terminatesBy env.unordered n = terminatesBy env n := rfl
theorem terminatesBy_empty (n : Nat) : terminatesBy ({} : Env) n = false := rfl

/-- With every order open, an effect other than a host effect is in turn,
and a host effect is in turn unless the host has terminated at its place. -/
theorem inTurn_unordered (env : Env) (m : Machine P) (s : StrandId) (k : Nat) (x : Effect)
    (hx : x = .host → terminatesBy env (m.hostDone + k) = false) :
    inTurn env.unordered m s k x = true := by
  cases x with
  | inner => rfl
  | shared => simp [inTurn, unordered_sharedOrder, namesNext]
  | host => simp [inTurn, unordered_hostOrder, namesNext, terminatesBy_unordered, hx rfl]
  | handleEnd o =>
    simp only [inTurn]
    split <;> simp [unordered_handleEndOrder, namesNext]
  | ending => simp [inTurn, unordered_firstEnd, namesNext]

/-- Under the empty environment with every order open, every effect is in
turn: it names no termination. -/
theorem stepInTurn_empty (m : Machine P) (s : StrandId) (e : List Effect) :
    stepInTurn ({} : Env).unordered m s e = true := by
  unfold stepInTurn
  rw [List.all_eq_true]
  intro i _
  split
  · exact inTurn_unordered _ _ _ _ _ fun _ => terminatesBy_empty _
  · rfl

/-- With every order open, a strand that does not read the environment takes
under the empty environment each step it takes under another. -/
theorem stepBy_empty {env : Env} {m m' : Machine P} {s : StrandId} (h : readsEnv c m s = false)
    (hs : stepBy c env.unordered m s = some m') : stepBy c ({} : Env).unordered m s = some m' := by
  have he := stepStrand_unordered (c := c) (env₁ := env) (env₂ := ({} : Env)) h
  unfold stepBy at hs ⊢
  rw [← he]
  cases hst : stepStrand c env.unordered m s with
  | next n e =>
    rw [hst] at hs
    dsimp only at hs ⊢
    rw [stepInTurn_empty]
    split at hs
    · simpa using hs
    · cases hs
  | stop _ => rw [hst] at hs; cases hs
  | completed => rw [hst] at hs; cases hs
  | absent => rw [hst] at hs; cases hs

/-- The host produces no outcome for a strand that does not read the
environment: it waits for no host outcome. -/
theorem produceStep_none {env : Env} {m : Machine P} {s : StrandId}
    (h : readsEnv c m s = false) (he : m.ended = none) : produceStep env m s = none := by
  unfold produceStep
  split
  · rfl
  · rename_i st hs
    split
    · rename_i k dest writes next hm
      split
      · rename_i hcond
        have hc : st.completed = false := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          exact hcond.1
        simp [readsEnv, he, hs, hc, hm] at h
      · rfl
    · rfl

end Kernel
