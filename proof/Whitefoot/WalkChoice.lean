import Whitefoot.WalkSafe

/-!
# Walks of a code whose rows read the overlap choice

`walk_unordered_envFree` and `walk_safe` (`Walk.lean`, `WalkSafe.lean`) carry
a walk under one environment to every environment when no strand's next
step reads the environment beyond its orders. A row that ends with an
overlap site reads the implementation's choice, so they do not apply to a
code with sites. This file gives the lemma such a code needs: a walk whose
machines read no input of the execution, and read the choice only at keys
where two environments choose alike, is the same under both with every order
open (`walk_unordered_choice`); and what a true walk under one environment
proves under every environment that chooses as it does at the one key its
strands read (`walk_safe_choice`). A code with one site that one strand
reaches once takes the two choices there, so a walk under each covers every
environment.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for part L14's first case of automatic
overlap and for part L12.
-/

namespace Kernel

variable {C P α : Type} [Code C P]

section Choice

variable {c : C} {env : Env} {node : Machine P → Bool} {carry : α → Machine P → α}
  {leaf : α → Machine P → Bool}

private theorem strands_filterMap_congr {β γ : Type} {f g : β → Option γ} {l : List β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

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
        exact strands_filterMap_congr fun st _ =>
          stepBy_choice (readsInputs_of_inputFree (h m hn).1 st.id)
            fun st' hst' => (h m hn).2 st' (mem_of_strand? hst')
      rw [walk_succ, walk_succ, hnext]
      simp only [ih]

end Choice

/-! ## A walk under one choice at one site -/

/-- Whether every strand of `m` whose next step reads the implementation's
choice reads it at the key `k`. -/
def choiceAt (c : C) (k : StrandId × Nat) (m : Machine P) : Bool :=
  m.strands.all fun st => (choiceKey c m st).all fun k' => decide (k' = k)

/-- The test at each machine of a walk that `walk_safe_choice` reads: no
strand's next step reads an input or is stuck with every order open under
`e₀`, and each that reads the choice reads it at `k`. -/
def checkedAt (c : C) (e₀ : Env) (k : StrandId × Nat) (m : Machine P) : Bool :=
  inputFree c m && noneStuck c e₀.unordered m && choiceAt c k m

theorem checkedAt_parts {c : C} {e₀ : Env} {k : StrandId × Nat} :
    ∀ m : Machine P, checkedAt c e₀ k m = true →
      inputFree c m = true ∧ noneStuck c e₀.unordered m = true ∧ choiceAt c k m = true := by
  intro m h
  simpa only [checkedAt, Bool.and_eq_true, and_assoc] using h

theorem key_of_choiceAt {c : C} {k k' : StrandId × Nat} {m : Machine P} {st : Strand P}
    (h : choiceAt c k m = true) (hst : st ∈ m.strands) (hk : choiceKey c m st = some k') : k' = k := by
  have hall := List.all_eq_true.mp h st hst
  simpa [hk] using hall

/-- What a true walk under one environment `e₀` with every order open proves
when its test at each machine includes `inputFree` and `noneStuck`, and every
strand that reads the implementation's choice reads it at the one key `k`:
under every environment that chooses at `k` as `e₀` does, with every order
open, no machine an execution reaches has a stuck strand, every sequence of
steps that ends where no strand has a step passes `leaf` with the value
carried along it, and from every machine an execution reaches some execution
ends. A code with one overlap site that one strand reaches once takes the two
choices there; a walk under each, the one that takes the site and the one
that does not, covers every environment. -/
theorem walk_safe_choice {c : C} {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α} {m₀ : Machine P} {e₀ : Env} {k : StrandId × Nat}
    (hw : walk c e₀.unordered node carry leaf n a m₀ = true)
    (hnode : ∀ x, node x = true →
      inputFree c x = true ∧ noneStuck c e₀.unordered x = true ∧ choiceAt c k x = true)
    (env : Env) (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2) :
    (∀ m, Reaches c env.unordered m₀ m → ∀ s why, stepStrand c env.unordered m s ≠ .stop (.stuck why)) ∧
      (∀ w m, Confluence.Path (stepBy c env.unordered) m₀ w m → Final c env.unordered m →
        leaf (carryAlong c env.unordered carry a m₀ w) m = true) ∧
      (∀ m, Reaches c env.unordered m₀ m →
        ∃ m', Reaches c env.unordered m m' ∧ Final c env.unordered m') := by
  have hagree : ∀ x, node x = true → inputFree c x = true ∧ ∀ st ∈ x.strands, ∀ k',
      choiceKey c x st = some k' → env.overlap k'.1 k'.2 = e₀.overlap k'.1 k'.2 := by
    intro x hx
    obtain ⟨hin, _, hch⟩ := hnode x hx
    refine ⟨hin, fun st hst k' hk' => ?_⟩
    rw [key_of_choiceAt hch hst hk']
    exact hk
  have he : walk c env.unordered node carry leaf n a m₀ = true := by
    rw [walk_unordered_choice hagree]
    exact hw
  refine ⟨?_, fun w m hp hf => walk_final he hp hf, fun m hr => walk_ends he hr⟩
  intro m hr s why
  have hm := walk_reaches he hr
  have hn := hnode m hm
  rw [stepStrand_choice (env₂ := e₀) (readsInputs_of_inputFree hn.1 s)
    fun st hst k' hk' => (hagree m hm).2 st (mem_of_strand? hst) k' hk']
  exact stepStrand_not_stuck hn.2.1 s why

end Kernel
