import Whitefoot.Statements
import Whitefoot.FairEnd

/-!
# The walk of every interleaving, and what a true walk proves

`walk` takes every step each strand of a machine has, from each machine it
reaches, up to a number of steps. At each machine it applies a test the
caller gives (`node`); along each sequence of steps it carries a value the
caller updates at each step (`carry`); at each machine where no strand has a
step it tests that value and the machine (`leaf`). It is a `Bool` the kernel
can evaluate (`decide +kernel`) for one code and one environment.

A true walk proves, of every execution from its machine: every machine it
reaches passes `node` (`walk_reaches`); every sequence of steps that ends
where no strand has a step passes `leaf` with the value carried along it
(`walk_final`); every sequence of steps is shorter than the walk's number of
steps (`walk_bound`); from every machine it reaches some sequence of
steps ends where no strand has a step (`walk_ends`); and every fair execution
(`Fair`) reaches a machine where no strand has a step and stays there, which
passes `leaf` with the value carried along the steps the execution took
(`walk_fair`).

A walk runs under one environment. `envFree` tests that no strand's next
step reads the environment beyond its orders and its exhaustion. Under
`Env.unordered`, a machine that passes it takes the same steps under every
environment (`stepBy_envFree`), so a walk whose `node` includes it is true
under one environment exactly when it is true under every other
(`walk_unordered_envFree`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for part L14's first case and for part L12.
-/

namespace Kernel

variable {C P α : Type} [Code C P]

/-- The machines one step of a strand of `m` gives, in strand order. -/
def nextMachines (c : C) (env : Env) (m : Machine P) : List (Machine P) :=
  m.strands.filterMap fun st => stepBy c env m st.id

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

/-- The value carried along the steps of the strands `w` from `m`, from `a`. -/
def carryAlong (c : C) (env : Env) (carry : α → Machine P → α) :
    α → Machine P → List StrandId → α
  | a, _, [] => a
  | a, m, s :: w =>
    match stepBy c env m s with
    | some m' => carryAlong c env carry (carry a m') m' w
    | none => a

/-- Whether a control reads the environment beyond its orders and
exhaustion: an overlap site reads the implementation's choice, a host call
completing at once its outcome, and an input its value. -/
def Control.readsEnv : Control P → Bool
  | .overlap _ _ _ => true
  | .hostNow _ _ => true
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

/-- Whether strand `s`'s next step reads the environment beyond its orders
and exhaustion: it waits for a host outcome, or the row it executes ends
with an overlap site, a host call completing at once or an input. -/
def readsEnv (c : C) (m : Machine P) (s : StrandId) : Bool :=
  m.ended.isNone &&
    match m.strand? s with
    | none => false
    | some st =>
      !st.completed && st.pending.isEmpty &&
        match st.mode with
        | .host _ _ => true
        | .run => rowReadsEnv c m st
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

theorem carryAlong_cons {a : α} {m m' : Machine P} {s : StrandId} {w : List StrandId}
    (hs : stepBy c env m s = some m') :
    carryAlong c env carry a m (s :: w) = carryAlong c env carry (carry a m') m' w := by
  simp [carryAlong, hs]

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

theorem mem_nextMachines {m m' : Machine P} {s : StrandId} (h : stepBy c env m s = some m') :
    m' ∈ nextMachines c env m := by
  obtain ⟨st, hst, hid⟩ := strand_of_stepBy h
  subst hid
  show m' ∈ m.strands.filterMap fun st => stepBy c env m st.id
  exact List.mem_filterMap.mpr ⟨st, hst, h⟩

theorem final_of_nextMachines {m : Machine P} (h : nextMachines c env m = []) : Final c env m := by
  intro s
  cases hs : stepBy c env m s with
  | none => rfl
  | some m' =>
    have hm := mem_nextMachines hs
    rw [h] at hm
    simp at hm

theorem nextMachines_of_final {m : Machine P} (h : Final c env m) : nextMachines c env m = [] := by
  cases hn : nextMachines c env m with
  | nil => rfl
  | cons x xs =>
    have hx : x ∈ m.strands.filterMap fun st => stepBy c env m st.id := by
      show x ∈ nextMachines c env m
      rw [hn]
      simp
    obtain ⟨st, _, hst⟩ := List.mem_filterMap.mp hx
    rw [h st.id] at hst
    cases hst

theorem walk_succ_of_final {n : Nat} {a : α} {m : Machine P} (h : Final c env m) :
    walk c env node carry leaf (n + 1) a m = (node m && leaf a m) := by
  (rw [walk_succ, nextMachines_of_final h]) <;> rfl

theorem walk_succ_of_step {n : Nat} {a : α} {m m' : Machine P} {s : StrandId}
    (h : stepBy c env m s = some m') :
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
theorem walk_step {n : Nat} {a : α} {m m' : Machine P} {s : StrandId}
    (h : walk c env node carry leaf (n + 1) a m = true) (hs : stepBy c env m s = some m') :
    walk c env node carry leaf n (carry a m') m' = true := by
  rw [walk_succ_of_step hs] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 m' (mem_nextMachines hs)

/-- A true walk is true at the end of each sequence of steps from its
machine, with the value carried along it and as many steps less. -/
theorem walk_path {n : Nat} {a : α} {m m' : Machine P} {w : List StrandId}
    (h : walk c env node carry leaf n a m = true) (hp : Confluence.Path (stepBy c env) m w m') :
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
    Reaches c env m m' ↔ ∃ w, Confluence.Path (stepBy c env) m w m' := by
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
strand has a step passes `leaf` with the value carried along it. -/
theorem walk_final {n : Nat} {a : α} {m m' : Machine P} {w : List StrandId}
    (h : walk c env node carry leaf n a m = true) (hp : Confluence.Path (stepBy c env) m w m')
    (hf : Final c env m') : leaf (carryAlong c env carry a m w) m' = true := by
  obtain ⟨hlt, hw⟩ := walk_path h hp
  obtain ⟨k, hk⟩ : ∃ k, n - w.length = k + 1 := ⟨n - w.length - 1, by omega⟩
  rw [hk, walk_succ_of_final hf] at hw
  simp only [Bool.and_eq_true] at hw
  exact hw.2

/-- Every sequence of steps from a true walk's machine is shorter than the
walk's number of steps. -/
theorem walk_bound {n : Nat} {a : α} {m m' : Machine P} {w : List StrandId}
    (h : walk c env node carry leaf n a m = true) (hp : Confluence.Path (stepBy c env) m w m') :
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
      have hx : x ∈ m.strands.filterMap fun st => stepBy c env m st.id := by
        show x ∈ nextMachines c env m
        rw [hn]
        simp
      obtain ⟨st, _, hs⟩ := List.mem_filterMap.mp hx
      obtain ⟨m', hr, hf⟩ := walk_ends_from k (carry a x) x (walk_step h hs)
      exact ⟨m', Reaches.step m x m' st.id hs hr, hf⟩

/-- From every machine a true walk's machine reaches, some sequence of steps
ends where no strand has a step. -/
theorem walk_ends {n : Nat} {a : α} {m m' : Machine P}
    (h : walk c env node carry leaf n a m = true) (hr : Reaches c env m m') :
    ∃ m'', Reaches c env m' m'' ∧ Final c env m'' := by
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr
  exact walk_ends_from _ _ _ (walk_path h hp).2

/-! ## What a true walk proves of a fair execution -/

/-- The value carried along a sequence of steps and one step more is the
value at its end carried to the machine that step gives. -/
theorem carryAlong_append_step {s : StrandId} {m'' : Machine P} :
    ∀ {w : List StrandId} {a : α} {m m' : Machine P},
      Confluence.Path (stepBy c env) m w m' → stepBy c env m' s = some m'' →
      carryAlong c env carry a m (w ++ [s]) = carry (carryAlong c env carry a m w) m''
  | [], a, m, m', hp, hs => by
    cases hp
    simp [carryAlong, hs]
  | t :: w, a, m, m', hp, hs => by
    obtain ⟨m₁, ht, hp'⟩ := Confluence.Path.uncons hp
    rw [List.cons_append, carryAlong_cons ht, carryAlong_cons ht]
    exact carryAlong_append_step hp' hs

/-- At each turn of an execution that follows its schedule, the value carried
along the steps it took stays, or is carried to that turn's machine. -/
theorem carryAlong_takenSteps_succ {ms : Nat → Machine P} {sched : Nat → StrandId} {a : α}
    (hstep : ∀ n, ms (n + 1) = (stepBy c env (ms n) (sched n)).getD (ms n)) (n : Nat) :
    carryAlong c env carry a (ms 0) (takenSteps c env ms sched (n + 1)) =
        carryAlong c env carry a (ms 0) (takenSteps c env ms sched n) ∨
      carryAlong c env carry a (ms 0) (takenSteps c env ms sched (n + 1)) =
        carry (carryAlong c env carry a (ms 0) (takenSteps c env ms sched n)) (ms (n + 1)) := by
  cases h : stepBy c env (ms n) (sched n) with
  | none =>
    left
    simp only [takenSteps, h]
  | some m' =>
    right
    have e : ms (n + 1) = m' := by simp [hstep n, h]
    simp only [takenSteps, h]
    rw [e]
    exact carryAlong_append_step (path_takenSteps c env ms sched hstep n) h

/-- A fair execution from a true walk's machine reaches a machine where no
strand has a step and stays there, and that machine passes `leaf` with the
value carried along the steps the execution took to it. -/
theorem walk_fair {n : Nat} {a : α} {ms : Nat → Machine P} {sched : Nat → StrandId}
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
    (h : ctl.readsEnv = false) :
    applyControl e₁ m st f callers ctl accs eff = applyControl e₂ m st f callers ctl accs eff := by
  cases ctl <;> first | rfl | simp [Control.readsEnv] at h

theorem rowStep_env {e₁ e₂ : Env} {m : Machine P} {st : Strand P}
    (h : rowReadsEnv c m st = false) : rowStep c e₁ m st = rowStep c e₂ m st := by
  cases hf : st.frames with
  | nil => simp [rowStep, hf]
  | cons f callers =>
    cases hr : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | stuck _ => simp [rowStep, hf, hr]
    | ok store evs ctl =>
      have hctl : ctl.readsEnv = false := by simpa [rowReadsEnv, hf, hr] using h
      simp only [rowStep, hf, hr]
      exact applyControl_env hctl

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
            exact rowStep_env hrow
          | joining _ _ _ => simp [stepStrand, he, hst, hc, hp, hm, exhausted_unordered]
          | host _ _ => simp [readsEnv, he, hst, hc, hp, hm] at h
          | atomic _ _ _ _ => simp [stepStrand, he, hst, hc, hp, hm, exhausted_unordered]

theorem readsEnv_of_envFree {m : Machine P} {st : Strand P} (h : envFree c m = true)
    (hst : st ∈ m.strands) : readsEnv c m st.id = false := by
  have := List.all_eq_true.mp h st hst
  simpa using this

/-- With every order open, no strand of a machine that passes `envFree`
takes a step that differs between two environments; a strand the machine
does not have takes none under either. -/
theorem stepStrand_envFree {env₁ env₂ : Env} {m : Machine P} (h : envFree c m = true)
    (s : StrandId) : stepStrand c env₁.unordered m s = stepStrand c env₂.unordered m s := by
  apply stepStrand_unordered
  cases hs : m.strand? s with
  | none => simp [readsEnv, hs]
  | some st =>
    have hf : m.strands.find? (·.id == s) = some st := hs
    have hid : st.id = s := by simpa using List.find?_some hf
    rw [← hid]
    exact readsEnv_of_envFree h (List.mem_of_find?_eq_some hf)

private theorem filterMap_congr_mem {β γ : Type} {f g : β → Option γ} {l : List β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem stepBy_of_stepStrand {env₁ env₂ : Env} {m : Machine P} {s : StrandId}
    (h : stepStrand c env₁.unordered m s = stepStrand c env₂.unordered m s) :
    stepBy c env₁.unordered m s = stepBy c env₂.unordered m s := by
  unfold stepBy
  (rw [h]) <;> rfl

theorem stepBy_unordered {env₁ env₂ : Env} {m : Machine P} {s : StrandId}
    (h : readsEnv c m s = false) :
    stepBy c env₁.unordered m s = stepBy c env₂.unordered m s :=
  stepBy_of_stepStrand (stepStrand_unordered h)

theorem stepBy_envFree {env₁ env₂ : Env} {m : Machine P} (h : envFree c m = true) (s : StrandId) :
    stepBy c env₁.unordered m s = stepBy c env₂.unordered m s :=
  stepBy_of_stepStrand (stepStrand_envFree h s)

/-- A walk whose `node` holds only where no strand reads the environment is
the same under every environment with every order open. -/
theorem walk_unordered {env₁ env₂ : Env} {n : Nat} {a : α} {m : Machine P}
    (h : ∀ x, node x = true → ∀ st ∈ x.strands, readsEnv c x st.id = false) :
    walk c env₁.unordered node carry leaf n a m = walk c env₂.unordered node carry leaf n a m := by
  induction n generalizing a m with
  | zero => rfl
  | succ k ih =>
    cases hn : node m with
    | false => (rw [walk_succ, walk_succ, hn]) <;> rfl
    | true =>
      have hnext : nextMachines c env₁.unordered m = nextMachines c env₂.unordered m := by
        unfold nextMachines
        exact filterMap_congr_mem fun st hst => stepBy_unordered (h m hn st hst)
      rw [walk_succ, walk_succ, hnext]
      simp only [ih]

/-- A walk whose `node` includes `envFree` is the same under every
environment with every order open. -/
theorem walk_unordered_envFree {env₁ env₂ : Env} {n : Nat} {a : α} {m : Machine P}
    (h : ∀ x, node x = true → envFree c x = true) :
    walk c env₁.unordered node carry leaf n a m = walk c env₂.unordered node carry leaf n a m :=
  walk_unordered fun x hx _ hst => readsEnv_of_envFree (h x hx) hst

/-! ## Every environment that chooses alike at the sites a walk reaches

An overlap site reads the implementation's choice at the key of the site, the
origin of the frame that reaches it and how many sites that origin reached
before (`applyControl`). A walk whose machines read no input of the
execution, and read the choice only at keys where two environments choose
alike, is the same under both with every order open. -/

/-- Whether a control reads an input of the execution beyond its orders: a
host call completing at once its outcome, and an input its value. -/
def Control.readsInputs : Control P → Bool
  | .hostNow _ _ => true
  | .input _ _ => true
  | _ => false

/-- Whether the row at the running frame of `st` ends with a control that
reads an input. -/
def rowReadsInputs (c : C) (m : Machine P) (st : Strand P) : Bool :=
  match st.frames with
  | [] => false
  | f :: _ =>
    match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | .ok _ _ ctl => ctl.readsInputs
    | .stuck _ => false

/-- Whether strand `s`'s next step reads an input of the execution beyond
its orders: it waits for a host outcome, or the row it executes ends with a
host call completing at once or an input. -/
def readsInputs (c : C) (m : Machine P) (s : StrandId) : Bool :=
  m.ended.isNone &&
    match m.strand? s with
    | none => false
    | some st =>
      !st.completed && st.pending.isEmpty &&
        match st.mode with
        | .host _ _ => true
        | .run => rowReadsInputs c m st
        | _ => false

/-- Whether no strand of the machine reads an input in its next step. -/
def inputFree (c : C) (m : Machine P) : Bool :=
  m.strands.all fun st => !readsInputs c m st.id

/-- The key at which the row at the running frame of `st` reads the
implementation's choice, when it ends with an overlap site: that frame's
origin, and how many sites that origin reached before, counted in the machine
the row's accesses leave, as `rowStep` hands it to `applyControl`. -/
def rowChoiceKey (c : C) (m : Machine P) (st : Strand P) : Option (StrandId × Nat) :=
  match st.frames with
  | [] => none
  | f :: _ =>
    match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | .ok store evs (.overlap _ _ _) =>
      let m1 := (({ m with store } : Machine P).emit st.id (evs.map RowEvent.toEvKind)).noteClaims
        (RowEvent.accesses evs)
      some (f.origin, (m1.counts f.origin).sites)
    | _ => none

/-- The key at which strand `st`'s next step reads the implementation's
choice: its row's key (`rowChoiceKey`) when that step executes the row, the
execution not having ended and the strand having not completed, owing no
pending step and running; none otherwise. A strand that took a site's
permission waits at the site's row for its members to join, and executes no
row there again. -/
def choiceKey (c : C) (m : Machine P) (st : Strand P) : Option (StrandId × Nat) :=
  if m.ended.isNone && !st.completed && st.pending.isEmpty &&
      (match st.mode with | .run => true | _ => false) then rowChoiceKey c m st
  else none

theorem applyControl_overlap {e₁ e₂ : Env} {m : Machine P} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {ms : List (P × List (String × Held))} {cells : List Cell} {next : P}
    {accs : List Access} {eff : List Effect}
    (h : e₁.overlap f.origin (m.counts f.origin).sites = e₂.overlap f.origin (m.counts f.origin).sites) :
    applyControl e₁ m st f callers (.overlap ms cells next) accs eff =
      applyControl e₂ m st f callers (.overlap ms cells next) accs eff := by
  simp only [applyControl, h]

theorem rowStep_choice {e₁ e₂ : Env} {m : Machine P} {st : Strand P}
    (hin : rowReadsInputs c m st = false)
    (hk : ∀ k, rowChoiceKey c m st = some k → e₁.overlap k.1 k.2 = e₂.overlap k.1 k.2) :
    rowStep c e₁ m st = rowStep c e₂ m st := by
  cases hf : st.frames with
  | nil => simp [rowStep, hf]
  | cons f callers =>
    cases hr : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | stuck _ => simp [rowStep, hf, hr]
    | ok store evs ctl =>
      simp only [rowStep, hf, hr]
      cases hov : ctl.readsEnv with
      | false => exact applyControl_env hov
      | true =>
        cases ctl with
        | overlap ms cells next =>
          have hkey := hk (f.origin, (((({ m with store } : Machine P).emit st.id
            (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)).counts f.origin).sites)
            (by simp only [rowChoiceKey, hf, hr] <;> rfl)
          exact applyControl_overlap hkey
        | hostNow _ _ => simp [rowReadsInputs, hf, hr, Control.readsInputs] at hin
        | input _ _ => simp [rowReadsInputs, hf, hr, Control.readsInputs] at hin
        | _ => simp [Control.readsEnv] at hov

/-- With every order open, a strand whose next step reads no input, and reads
the choice only at a key where two environments choose alike, takes the same
step under both. -/
theorem stepStrand_choice {env₁ env₂ : Env} {m : Machine P} {s : StrandId}
    (hin : readsInputs c m s = false)
    (hk : ∀ st, m.strand? s = some st → ∀ k, choiceKey c m st = some k →
      env₁.overlap k.1 k.2 = env₂.overlap k.1 k.2) :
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
            have hrow : rowReadsInputs c m st = false := by
              simpa [readsInputs, he, hst, hc, hp, hm] using hin
            have hkey : choiceKey c m st = rowChoiceKey c m st := by
              simp [choiceKey, he, hc, hp, hm]
            simp only [stepStrand, he, hst, hc, hp, hm, exhausted_unordered, Bool.false_eq_true,
              ite_false]
            exact rowStep_choice hrow fun k h => hk st hst k (by rw [hkey]; exact h)
          | joining _ _ _ => simp [stepStrand, he, hst, hc, hp, hm, exhausted_unordered]
          | host _ _ => simp [readsInputs, he, hst, hc, hp, hm] at hin
          | atomic _ _ _ _ => simp [stepStrand, he, hst, hc, hp, hm, exhausted_unordered]

theorem stepBy_choice {env₁ env₂ : Env} {m : Machine P} {s : StrandId}
    (hin : readsInputs c m s = false)
    (hk : ∀ st, m.strand? s = some st → ∀ k, choiceKey c m st = some k →
      env₁.overlap k.1 k.2 = env₂.overlap k.1 k.2) :
    stepBy c env₁.unordered m s = stepBy c env₂.unordered m s :=
  stepBy_of_stepStrand (stepStrand_choice hin hk)

/-- A strand a machine finds by its id is one of its strands. -/
theorem mem_of_strand? {m : Machine P} {s : StrandId} {st : Strand P} (h : m.strand? s = some st) :
    st ∈ m.strands := by
  have hf : m.strands.find? (·.id == s) = some st := h
  exact List.mem_of_find?_eq_some hf

/-- A machine that passes `inputFree` has no strand whose next step reads an
input; a strand it does not have reads none. -/
theorem readsInputs_of_inputFree {m : Machine P} (h : inputFree c m = true) (s : StrandId) :
    readsInputs c m s = false := by
  cases hs : m.strand? s with
  | none => simp [readsInputs, hs]
  | some st =>
    have hf : m.strands.find? (·.id == s) = some st := hs
    have hid : st.id = s := by simpa using List.find?_some hf
    have hall := List.all_eq_true.mp h st (List.mem_of_find?_eq_some hf)
    rw [← hid]
    simpa using hall

/-- A walk whose `node` holds only where no strand reads an input, and where
each strand that reads the choice reads it at a key at which `env₁` and
`env₂` choose alike, is the same under both with every order open. -/
theorem walk_unordered_choice {env₁ env₂ : Env} {n : Nat} {a : α} {m : Machine P}
    (h : ∀ x, node x = true → inputFree c x = true ∧ ∀ st ∈ x.strands, ∀ k, choiceKey c x st = some k →
      env₁.overlap k.1 k.2 = env₂.overlap k.1 k.2) :
    walk c env₁.unordered node carry leaf n a m = walk c env₂.unordered node carry leaf n a m := by
  induction n generalizing a m with
  | zero => rfl
  | succ k ih =>
    cases hn : node m with
    | false => (rw [walk_succ, walk_succ, hn]) <;> rfl
    | true =>
      have hnext : nextMachines c env₁.unordered m = nextMachines c env₂.unordered m := by
        unfold nextMachines
        exact filterMap_congr_mem fun st _ =>
          stepBy_choice (readsInputs_of_inputFree (h m hn).1 st.id)
            fun st' hst' => (h m hn).2 st' (mem_of_strand? hst')
      rw [walk_succ, walk_succ, hnext]
      simp only [ih]

end Kernel
