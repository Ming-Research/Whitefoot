module

public import Whitefoot.WalkSafe

/-!
# Walks of a code whose rows read the overlap choice

`walk_safe` (`WalkSafe.lean`) carries a walk under the empty environment to
every environment when no strand's next step reads the environment beyond
its orders. A row that ends with an overlap site reads the implementation's
choice, so it does not apply to a code with sites. This file gives what such
a code needs. A walk under a base environment `e₀` that names no termination,
whose machines read no input of the execution and read the choice only at
one key `k`, covers every environment that chooses at `k` as `e₀` does: every
machine an execution under it reaches is one the walk reaches, or the host's
termination of one (`reaches_choice`), and `walk_safe_choice` gathers what
follows, in the form of `walk_safe`. A code with one site that one strand
reaches once takes the two choices there, so a walk under each covers every
environment.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for part L14's first case of automatic
overlap and for part L12.
-/

@[expose] public section


namespace Kernel

variable {C P α : Type} [Code C P]

section Choice

variable {c : C}

/-! ## What a step reads

An overlap site reads the implementation's choice at the key of the site, the
origin of the frame that reaches it and how many sites that origin reached
before (`applyControl`). A step that reads no input of the execution, and
reads the choice only at a key where two environments choose alike, is the
same under both with every order open. -/

/-- Whether a control reads an input of the execution beyond its orders: a
host call its outcome, and an input its value. -/
def Control.readsInputs : Control P → Bool
  | .host _ _ _ _ _ _ => true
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

/-- Whether strand `s`'s next step, or the host's production of its outcome,
reads an input of the execution beyond its orders: it is at a host call,
whose outcome the host produces, or the row it executes ends with a host call
or an input. -/
def readsInputs (c : C) (m : Machine P) (s : StrandId) : Bool :=
  m.ended.isNone &&
    match m.strand? s with
    | none => false
    | some st =>
      !st.completed &&
        match st.mode with
        | .host _ _ _ _ _ => true
        | .run => st.pending.isEmpty && rowReadsInputs c m st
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
  | f :: fs =>
    match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | .ok store evs (.overlap ms cells next) =>
      let m1 := (({ m with store } : Machine P).emit st.id ((rowStamp c m store st f fs (.overlap ms cells next)).kinds evs)).noteClaims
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
    (order : e₁.inputs.sharedOrder = e₂.inputs.sharedOrder)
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
      | false => exact applyControl_env order hov
      | true =>
        cases ctl with
        | overlap ms cells next =>
          have hkey := hk (f.origin, (((({ m with store } : Machine P).emit st.id
            ((rowStamp c m store st f callers (.overlap ms cells next)).kinds evs)).noteClaims (RowEvent.accesses evs)).counts f.origin).sites)
            (by simp only [rowChoiceKey, hf, hr] <;> rfl)
          exact applyControl_overlap hkey
        | host _ _ _ _ _ _ => simp [rowReadsInputs, hf, hr, Control.readsInputs] at hin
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
            exact rowStep_choice rfl hrow fun k h => hk st hst k (by rw [hkey]; exact h)
          | joining _ _ _ => simp [stepStrand, he, hst, hc, hp, hm, exhausted_unordered]
          | host _ _ _ _ _ => simp [readsInputs, he, hst, hc, hm] at hin
          | atomic _ _ _ _ => simp [stepStrand, he, hst, hc, hp, hm, exhausted_unordered]

/-- Under an environment that names no termination, with every order open,
every effect is in turn. -/
theorem stepInTurn_free {e₀ : Env} (h0 : e₀.inputs.termination = none) (m : Machine P)
    (s : StrandId) (e : List Effect) : stepInTurn e₀.unordered m s e = true := by
  unfold stepInTurn
  rw [List.all_eq_true]
  intro i _
  split
  · exact inTurn_unordered _ _ _ _ _ fun _ => by simp [terminatesBy, h0]
  · rfl

/-- With every order open, a strand whose next step reads no input, and reads
the choice only at a key where `env` and `e₀` choose alike, takes under `e₀`,
which names no termination, each step it takes under `env`. -/
theorem stepBy_choice {env e₀ : Env} (h0 : e₀.inputs.termination = none) {m m' : Machine P}
    {s : StrandId} (hin : readsInputs c m s = false)
    (hk : ∀ st, m.strand? s = some st → ∀ k, choiceKey c m st = some k →
      env.overlap k.1 k.2 = e₀.overlap k.1 k.2)
    (hs : stepBy c env.unordered m s = some m') : stepBy c e₀.unordered m s = some m' := by
  have he := stepStrand_choice (c := c) (env₁ := env) (env₂ := e₀) hin hk
  unfold stepBy at hs ⊢
  rw [← he]
  cases hst : stepStrand c env.unordered m s with
  | next n e =>
    rw [hst] at hs
    dsimp only at hs ⊢
    rw [stepInTurn_free h0]
    split at hs
    · simpa using hs
    · cases hs
  | stop _ => rw [hst] at hs; cases hs
  | completed => rw [hst] at hs; cases hs
  | absent => rw [hst] at hs; cases hs

/-- The host produces no outcome for a strand that reads no input: it waits
for no host outcome. -/
theorem produceStep_noInput {env : Env} {m : Machine P} {s : StrandId}
    (h : readsInputs c m s = false) (he : m.ended = none) : produceStep env m s = none := by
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
        simp [readsInputs, he, hs, hc, hm] at h
      · rfl
    · rfl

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

end Choice

/-! ## A walk under one choice at one site -/

/-- Whether every strand of `m` whose next step reads the implementation's
choice reads it at the key `k`. -/
def choiceAt (c : C) (k : StrandId × Nat) (m : Machine P) : Bool :=
  m.strands.all fun st => (choiceKey c m st).all fun k' => decide (k' = k)

/-- The test at each machine of a walk that `walk_safe_choice` reads: no
strand's next step reads an input, is stuck or takes more than one host
effect with every order open under `e₀`, and each that reads the choice reads
it at `k`. -/
def checkedAt (c : C) (e₀ : Env) (k : StrandId × Nat) (m : Machine P) : Bool :=
  inputFree c m && noneStuck c e₀.unordered m && oneHost c e₀.unordered m && choiceAt c k m

theorem checkedAt_parts {c : C} {e₀ : Env} {k : StrandId × Nat} :
    ∀ m : Machine P, checkedAt c e₀ k m = true →
      inputFree c m = true ∧ noneStuck c e₀.unordered m = true ∧ oneHost c e₀.unordered m = true ∧
        choiceAt c k m = true := by
  intro m h
  simpa only [checkedAt, Bool.and_eq_true, and_assoc] using h

theorem key_of_choiceAt {c : C} {k k' : StrandId × Nat} {m : Machine P} {st : Strand P}
    (h : choiceAt c k m = true) (hst : st ∈ m.strands) (hk : choiceKey c m st = some k') : k' = k := by
  have hall := List.all_eq_true.mp h st hst
  simpa [hk] using hall

/-- Where every strand that reads the choice reads it at `k`, and `env` and
`e₀` choose alike at `k`, they choose alike at every key a strand reads. -/
theorem agree_of_choiceAt {c : C} {k : StrandId × Nat} {env e₀ : Env} {m : Machine P}
    (h : choiceAt c k m = true) (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2) (s : StrandId) :
    ∀ st, m.strand? s = some st → ∀ k', choiceKey c m st = some k' →
      env.overlap k'.1 k'.2 = e₀.overlap k'.1 k'.2 := by
  intro st hst k' hk'
  rw [key_of_choiceAt h (mem_of_strand? hst) hk']
  exact hk

section Reach

variable {c : C} {env e₀ : Env} {k : StrandId × Nat} {node : Machine P → Bool}
  {carry : α → Machine P → α} {leaf : α → Machine P → Bool} {n : Nat} {a : α} {m₀ : Machine P}

/-- Under every environment that chooses at `k` as `e₀` does, with every
order open, an execution from a machine whose walk under `e₀`, which names no
termination, is true, reads no input and reads the choice only at `k`,
reaches only machines the walk reaches and the host's termination of one. -/
theorem reaches_choice (h0 : e₀.inputs.termination = none)
    (hw : walk c e₀.unordered node carry leaf n a m₀ = true)
    (hnode : ∀ x, node x = true → inputFree c x = true ∧ choiceAt c k x = true)
    (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2) {m : Machine P}
    (hr : Reaches c env.unordered m₀ m) :
    Reaches c e₀.unordered m₀ m ∨
      ∃ x, Reaches c e₀.unordered m₀ x ∧ stepAt c env.unordered x .terminate = some m := by
  have key : ∀ {x y : Machine P}, Reaches c env.unordered x y → Reaches c e₀.unordered m₀ x →
      Reaches c e₀.unordered m₀ y ∨
        ∃ z, Reaches c e₀.unordered m₀ z ∧ stepAt c env.unordered z .terminate = some y := by
    intro x y hxy
    induction hxy with
    | refl x => exact fun hx => .inl hx
    | step x x₁ y src hs rest ih =>
      intro hx
      have free := hnode x (walk_reaches hw hx)
      cases src with
      | strand s =>
        simp only [stepAt] at hs
        exact ih (hx.tail (s := .strand s)
          (stepBy_choice h0 (readsInputs_of_inputFree free.1 s) (agree_of_choiceAt free.2 hk s) hs))
      | host s =>
        simp only [stepAt] at hs
        split at hs
        · rename_i hmay
          have he : x.ended = none := by
            simp only [Machine.hostMay, Bool.and_eq_true, Option.isNone_iff_eq_none] at hmay
            exact hmay.1
          rw [produceStep_noInput (readsInputs_of_inputFree free.1 s) he] at hs
          cases hs
        · cases hs
      | terminate =>
        have hy : y = x₁ := reaches_from_ended rest (terminate_shape hs).1
        subst hy
        exact .inr ⟨x, hx, hs⟩
  exact key hr (Reaches.refl m₀)

/-- The same of a sequence of steps: under every environment that chooses at
`k` as `e₀` does, with every order open, a sequence of steps from a machine
whose walk under `e₀` is true, reads no input and reads the choice only at
`k`, after one under `e₀`, is a sequence of steps under `e₀`, or one whose
last step is the host's termination. -/
theorem path_choice (h0 : e₀.inputs.termination = none)
    (hw : walk c e₀.unordered node carry leaf n a m₀ = true)
    (hnode : ∀ x, node x = true → inputFree c x = true ∧ choiceAt c k x = true)
    (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2) :
    ∀ {x y : Machine P} {w₀ w : List StepSource},
      Confluence.Path (stepAt c e₀.unordered) m₀ w₀ x →
      Confluence.Path (stepAt c env.unordered) x w y →
      Confluence.Path (stepAt c e₀.unordered) m₀ (w₀ ++ w) y ∨
        ∃ w' z, w₀ ++ w = w' ++ [.terminate] ∧ Confluence.Path (stepAt c e₀.unordered) m₀ w' z ∧
          stepAt c env.unordered z .terminate = some y := by
  intro x y w₀ w hx hp
  induction hp generalizing w₀ with
  | nil x => exact .inl (by simpa only [List.append_nil] using hx)
  | cons x x₁ y src w hs rest ih =>
    have free := hnode x (walk_reaches hw (reaches_iff_path.mpr ⟨w₀, hx⟩))
    cases src with
    | strand s =>
      simp only [stepAt] at hs
      have hs' : stepAt c e₀.unordered x (.strand s) = some x₁ :=
        stepBy_choice h0 (readsInputs_of_inputFree free.1 s) (agree_of_choiceAt free.2 hk s) hs
      have hx₁ := Confluence.Path.append hx (Confluence.Path.cons _ _ _ _ _ hs' (Confluence.Path.nil _))
      have e : w₀ ++ StepSource.strand s :: w = (w₀ ++ [.strand s]) ++ w := by simp
      rw [e]
      exact @ih (w₀ ++ [.strand s]) hx₁
    | host s =>
      simp only [stepAt] at hs
      split at hs
      · rename_i hmay
        have he : x.ended = none := by
          simp only [Machine.hostMay, Bool.and_eq_true, Option.isNone_iff_eq_none] at hmay
          exact hmay.1
        rw [produceStep_noInput (readsInputs_of_inputFree free.1 s) he] at hs
        cases hs
      · cases hs
    | terminate =>
      have hend := (terminate_shape hs).1
      clear ih
      cases rest with
      | nil => exact .inr ⟨w₀, x, rfl, hx, hs⟩
      | cons _ x₂ _ src' w' hs' _ =>
        rw [(final_of_ended (c := c) (env := env.unordered) hend) src'] at hs'
        cases hs'

end Reach

/-- A machine that reads no input, reads the choice only where `env` and
`e₀` choose alike and passes `oneHost` under `e₀`, which names no
termination, at which no source steps under `env` with every order open and
that has not ended, is one at which no source steps under `e₀` either. -/
theorem final_choice {c : C} {env e₀ : Env} {k : StrandId × Nat} {m : Machine P}
    (h0 : e₀.inputs.termination = none) (free : inputFree c m = true) (hch : choiceAt c k m = true)
    (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2) (one : oneHost c e₀.unordered m = true)
    (he : m.ended = none) (hf : Final c env.unordered m) : Final c e₀.unordered m := by
  intro src
  cases src with
  | strand s =>
    show stepBy c e₀.unordered m s = none
    cases hs : stepBy c e₀.unordered m s with
    | none => rfl
    | some y =>
      exfalso
      obtain ⟨n', e, hst⟩ := stepBy_next hs
      have hst' : stepStrand c env.unordered m s = .next n' e :=
        (stepStrand_choice (env₁ := env) (env₂ := e₀) (readsInputs_of_inputFree free s)
          (agree_of_choiceAt hch hk s)).trans hst
      have blocked : stepInTurn env.unordered m s e = false := by
        have h0' := hf (.strand s)
        simp only [stepAt, stepBy, hst'] at h0'
        cases hb : stepInTurn env.unordered m s e with
        | false => rfl
        | true => rw [hb] at h0'; simp at h0'
      have term := terminates_of_blocked blocked (oneHost_count one hst)
      have hmay : m.hostMay env.unordered = true := by
        simp [Machine.hostMay, he, exhausted_unordered]
      have ht := hf .terminate
      simp [stepAt, hmay] at ht
      have hsome := terminateStep_isSome (env := env.unordered) (m := m)
        (by rw [terminatesBy_unordered]; exact term)
      rw [ht] at hsome
      simp at hsome
  | host s =>
    simp only [stepAt]
    split
    · exact produceStep_noInput (readsInputs_of_inputFree free s) he
    · rfl
  | terminate =>
    simp only [stepAt]
    split
    · first
        | simp only [terminateStep, show e₀.unordered.inputs.termination = none from h0]
        | (unfold terminateStep; rw [show e₀.unordered.inputs.termination = none from h0])
    · rfl

/-- What a true walk under one environment `e₀`, which names no termination,
with every order open proves when its test at each machine includes
`checkedAt` at the one key `k`: under every environment that chooses at `k`
as `e₀` does, with every order open, no machine an execution reaches has a
stuck strand; a machine an execution reaches at which no source steps is,
unless the host ended the execution, one the walk reaches at which no source
steps; every machine an execution reaches is one the walk reaches or the
host's termination of one; and from every machine an execution reaches, some
sequence of steps ends where no source has a step. A code with one overlap
site that one strand reaches once takes the two choices there; a walk under
each, the one that takes the site and the one that does not, covers every
environment. -/
theorem walk_safe_choice {c : C} {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α} {m₀ : Machine P} {e₀ : Env} {k : StrandId × Nat}
    (hw : walk c e₀.unordered node carry leaf n a m₀ = true)
    (hnode : ∀ x, node x = true →
      inputFree c x = true ∧ noneStuck c e₀.unordered x = true ∧ oneHost c e₀.unordered x = true ∧
        choiceAt c k x = true)
    (h0 : e₀.inputs.termination = none)
    (env : Env) (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2) :
    (∀ m, Reaches c env.unordered m₀ m → ∀ s why, stepStrand c env.unordered m s ≠ .stop (.stuck why)) ∧
      (∀ m, Reaches c env.unordered m₀ m → Final c env.unordered m → m.endedByHost = false →
        Reaches c e₀.unordered m₀ m ∧ Final c e₀.unordered m) ∧
      (∀ m, Reaches c env.unordered m₀ m →
        Reaches c e₀.unordered m₀ m ∨
          ∃ x, Reaches c e₀.unordered m₀ x ∧ stepAt c env.unordered x .terminate = some m) ∧
      (∀ m, Reaches c env.unordered m₀ m →
        ∃ m', Reaches c env.unordered m m' ∧ Final c env.unordered m') := by
  have reads : ∀ x, node x = true → inputFree c x = true ∧ choiceAt c k x = true :=
    fun x hx => ⟨(hnode x hx).1, (hnode x hx).2.2.2⟩
  have reach := fun m (hr : Reaches c env.unordered m₀ m) => reaches_choice h0 hw reads hk hr
  refine ⟨?_, ?_, reach, ?_⟩
  · intro m hr s why
    rcases reach m hr with hm | ⟨x, _, ht⟩
    · have hn := hnode m (walk_reaches hw hm)
      rw [stepStrand_choice (env₂ := e₀) (readsInputs_of_inputFree hn.1 s)
        (agree_of_choiceAt hn.2.2.2 hk s)]
      exact stepStrand_not_stuck hn.2.1 s why
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (terminate_shape ht).1
      intro hs
      simp [stepStrand, hv] at hs
  · intro m hr hf hb
    rcases reach m hr with hm | ⟨x, _, ht⟩
    · refine ⟨hm, ?_⟩
      have hn := hnode m (walk_reaches hw hm)
      cases he : m.ended with
      | none => exact final_choice h0 hn.1 hn.2.2.2 hk hn.2.2.1 he hf
      | some v => exact final_of_ended (by simp [he])
    · rw [(terminate_shape ht).2.1] at hb
      cases hb
  · intro m hr
    obtain ⟨w, hp⟩ := reaches_iff_path.mp hr
    refine ends_of_bounded (B := n + 1) (fun w' m' hp' => ?_) _ w m (Nat.le_refl _) hp
    rcases path_choice h0 hw reads hk (Confluence.Path.nil _) hp' with
      hq | ⟨w'', _, hw', hq, _⟩
    · have := walk_bound hw hq
      simp only [List.nil_append] at this
      omega
    · have := walk_bound hw hq
      simp only [List.nil_append] at hw'
      subst hw'
      simp only [List.length_append, List.length_singleton]
      omega

end Kernel
