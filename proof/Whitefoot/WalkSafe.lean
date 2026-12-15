import Whitefoot.Walk
import Whitefoot.Determinism

/-!
# What a true walk proves of stuck strands, ends and every environment

`walk_safe` gathers the theorems of `Walk.lean` into the one form a proof of
a program's safety and progress takes from a walk. The kernel evaluates a
walk of one code under the empty environment with every order open, which
names no termination. When its test at each machine includes `checked`, the
walk covers every execution under every environment with every order open:

- every machine such an execution reaches is one the walk reaches, or the
  host's termination of one (`reaches_empty`): no strand of a machine that
  passes `envFree` waits for a host outcome, so the host produces none, and
  every step a strand takes there under another environment it takes under
  the empty one (`stepBy_empty`);
- no machine an execution reaches has a strand whose next step is stuck
  (`noneStuck`, carried from the empty environment to every other by
  `stepStrand_envFree`; a terminated execution has ended);
- a machine an execution reaches at which no source steps, and that the host
  did not end, is one the walk reaches at which no source steps
  (`final_empty`): another environment can only stop a strand's step at the
  place of its termination, and where the step takes one host effect at most
  (`oneHost`) the host can then terminate the execution.

It holds of any code and names no program.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for part L14's first case and its
variants.
-/

namespace Kernel

variable {C P α : Type} [Code C P]

/-- Whether no strand of `m` has a next step, under `env`, that is stuck. -/
def noneStuck (c : C) (env : Env) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match stepStrand c env m st.id with
    | .stop (.stuck _) => false
    | _ => true

/-- Whether no strand of `m` has a next step, under `env`, that takes more
than one host effect. -/
def oneHost (c : C) (env : Env) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match stepStrand c env m st.id with
    | .next _ e => decide (e.count .host ≤ 1)
    | _ => true

/-- The test at each machine of a walk that `walk_safe` reads: no strand's
next step reads the environment, none is stuck and none takes more than one
host effect with every order open, and the host has not ended the
execution. -/
def checked (c : C) (m : Machine P) : Bool :=
  envFree c m && noneStuck c ({} : Env).unordered m && oneHost c ({} : Env).unordered m &&
    !m.endedByHost

theorem checked_parts {c : C} :
    ∀ m : Machine P, checked c m = true →
      envFree c m = true ∧ noneStuck c ({} : Env).unordered m = true ∧
        oneHost c ({} : Env).unordered m = true ∧ m.endedByHost = false := by
  intro m h
  simp only [checked, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- A machine that passes `noneStuck` has no strand whose next step is
stuck; a strand the machine does not have takes no step at all. -/
theorem stepStrand_not_stuck {c : C} {env : Env} {m : Machine P}
    (h : noneStuck c env m = true) (s : StrandId) (why : String) :
    stepStrand c env m s ≠ .stop (.stuck why) := by
  intro hs
  cases hst : m.strand? s with
  | none =>
    unfold stepStrand at hs
    split at hs
    · simp at hs
    · simp [hst] at hs
  | some st =>
    have hf : m.strands.find? (·.id == s) = some st := hst
    have hid : st.id = s := by simpa using List.find?_some hf
    have hall := List.all_eq_true.mp h st (List.mem_of_find?_eq_some hf)
    rw [hid, hs] at hall
    simp at hall

/-- A step a machine that passes `oneHost` gives takes one host effect at
most. -/
theorem oneHost_count {c : C} {env : Env} {m n : Machine P} {s : StrandId} {e : List Effect}
    (one : oneHost c env m = true) (hst : stepStrand c env m s = .next n e) : e.count .host ≤ 1 := by
  obtain ⟨_, ⟨st, hs, _⟩, _⟩ := stepStrand_next_shape hst
  have hf : m.strands.find? (·.id == s) = some st := hs
  have hid : st.id = s := by simpa using List.find?_some hf
  have hall := List.all_eq_true.mp one st (List.mem_of_find?_eq_some hf)
  rw [hid, hst] at hall
  simpa using hall

/-- The host's termination ends the execution by the host, keeps the strands
and the store, and appends its event to the trace where the trace is kept. -/
theorem terminate_shape {c : C} {env : Env} {x m : Machine P} (h : stepAt c env x .terminate = some m) :
    m.ended.isSome = true ∧ m.endedByHost = true ∧ m.strands = x.strands ∧ m.store = x.store ∧
      ∃ v, m.trace = x.trace.push
          { strand := [], kind := .hostTermination v, origin := [], byHost := true } ∨
        m.trace = x.trace := by
  simp only [stepAt] at h
  split at h
  · unfold terminateStep at h
    split at h
    · rename_i k v _
      split at h
      · cases h
        refine ⟨rfl, rfl, rfl, rfl, v, ?_⟩
        cases hr : x.record
        · right
          simp [commit, hr]
        · left
          simp [commit, hr]
      · cases h
    · cases h
  · cases h

/-- Termination is enabled where the inputs say the host terminates. -/
theorem terminateStep_isSome {env : Env} {m : Machine P} (h : terminatesBy env m.hostDone = true) :
    (terminateStep env m).isSome = true := by
  unfold terminatesBy at h
  unfold terminateStep
  cases ht : env.inputs.termination with
  | none =>
    rw [ht] at h
    simp at h
  | some kv =>
    obtain ⟨k, v⟩ := kv
    rw [ht] at h
    simp at h
    simp [h]

/-- A host effect that comes before the last in a list of effects leaves
fewer host effects before it than the list has. -/
theorem count_take_lt {e : List Effect} {i : Nat} (hx : e[i]? = some .host) :
    (e.take i).count .host < e.count .host := by
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hx
  have hdrop : e.drop i = Effect.host :: e.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi, hget]
  have hsplit : e.count .host = (e.take i).count .host + (e.drop i).count .host := by
    rw [← List.count_append, List.take_append_drop]
  rw [hsplit, hdrop, List.count_cons_self]
  omega

/-- With every order open, the effects of a step that takes one host effect
at most are out of turn only where the host terminates at the place the
step's host effect would take. -/
theorem terminates_of_blocked {env : Env} {m : Machine P} {s : StrandId} {e : List Effect}
    (h : stepInTurn env.unordered m s e = false) (one : e.count .host ≤ 1) :
    terminatesBy env m.hostDone = true := by
  cases ht : terminatesBy env m.hostDone with
  | true => rfl
  | false =>
    exfalso
    have hin : stepInTurn env.unordered m s e = true := by
      unfold stepInTurn
      rw [List.all_eq_true]
      intro i _
      split
      · rename_i x hx
        apply inTurn_unordered
        intro hhost
        subst hhost
        have h0 : (e.take i).count .host = 0 := by
          have := count_take_lt hx
          omega
        rw [h0, Nat.add_zero]
        exact ht
      · rfl
    rw [hin] at h
    cases h

/-- Under every environment with every order open, an execution from a
machine whose walk under the empty environment is true and passes `envFree`
reaches only machines the walk reaches and the host's termination of one. -/
theorem reaches_empty {c : C} {env : Env} {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α} {m₀ m : Machine P}
    (hw : walk c ({} : Env).unordered node carry leaf n a m₀ = true)
    (hnode : ∀ x, node x = true → envFree c x = true)
    (hr : Reaches c env.unordered m₀ m) :
    Reaches c ({} : Env).unordered m₀ m ∨
      ∃ x, Reaches c ({} : Env).unordered m₀ x ∧ stepAt c env.unordered x .terminate = some m := by
  have key : ∀ {x y : Machine P}, Reaches c env.unordered x y → Reaches c ({} : Env).unordered m₀ x →
      Reaches c ({} : Env).unordered m₀ y ∨
        ∃ z, Reaches c ({} : Env).unordered m₀ z ∧ stepAt c env.unordered z .terminate = some y := by
    intro x y hxy
    induction hxy with
    | refl x => exact fun hx => .inl hx
    | step x x₁ y src hs rest ih =>
      intro hx
      have free := hnode x (walk_reaches hw hx)
      cases src with
      | strand s =>
        simp only [stepAt] at hs
        exact ih (hx.tail (s := .strand s) (stepBy_empty (readsEnv_free free s) hs))
      | host s =>
        simp only [stepAt] at hs
        split at hs
        · rename_i hmay
          have he : x.ended = none := by
            simp only [Machine.hostMay, Bool.and_eq_true, Option.isNone_iff_eq_none] at hmay
            exact hmay.1
          rw [produceStep_none (readsEnv_free free s) he] at hs
          cases hs
        · cases hs
      | terminate =>
        have hy : y = x₁ := reaches_from_ended rest (terminate_shape hs).1
        subst hy
        exact .inr ⟨x, hx, hs⟩
  exact key hr (Reaches.refl m₀)

/-- The same of a sequence of steps: under every environment with every
order open, a sequence of steps from a machine whose walk under the empty
environment is true and passes `envFree`, after one under the empty
environment, is a sequence of steps under the empty environment, or one
whose last step is the host's termination. -/
theorem path_empty {c : C} {env : Env} {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α} {m₀ : Machine P}
    (hw : walk c ({} : Env).unordered node carry leaf n a m₀ = true)
    (hnode : ∀ x, node x = true → envFree c x = true) :
    ∀ {x y : Machine P} {w₀ w : List StepSource},
      Confluence.Path (stepAt c ({} : Env).unordered) m₀ w₀ x →
      Confluence.Path (stepAt c env.unordered) x w y →
      Confluence.Path (stepAt c ({} : Env).unordered) m₀ (w₀ ++ w) y ∨
        ∃ w' z, w₀ ++ w = w' ++ [.terminate] ∧ Confluence.Path (stepAt c ({} : Env).unordered) m₀ w' z ∧
          stepAt c env.unordered z .terminate = some y := by
  intro x y w₀ w hx hp
  induction hp generalizing w₀ with
  | nil x => exact .inl (by simpa only [List.append_nil] using hx)
  | cons x x₁ y src w hs rest ih =>
    have free := hnode x (walk_reaches hw (reaches_iff_path.mpr ⟨w₀, hx⟩))
    cases src with
    | strand s =>
      simp only [stepAt] at hs
      have hs' : stepAt c ({} : Env).unordered x (.strand s) = some x₁ :=
        stepBy_empty (readsEnv_free free s) hs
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
        rw [produceStep_none (readsEnv_free free s) he] at hs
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

/-- A machine that passes `envFree` and `oneHost`, at which no source steps
under an environment with every order open and that has not ended, is one at
which no source steps under the empty environment either. -/
theorem final_empty {c : C} {env : Env} {m : Machine P} (free : envFree c m = true)
    (one : oneHost c ({} : Env).unordered m = true) (he : m.ended = none)
    (hf : Final c env.unordered m) : Final c ({} : Env).unordered m := by
  intro src
  cases src with
  | strand s =>
    show stepBy c ({} : Env).unordered m s = none
    cases hs : stepBy c ({} : Env).unordered m s with
    | none => rfl
    | some y =>
      exfalso
      obtain ⟨n', e, hst⟩ := stepBy_next hs
      have hst' : stepStrand c env.unordered m s = .next n' e :=
        (stepStrand_unordered (env₁ := env) (env₂ := ({} : Env)) (readsEnv_free free s)).trans hst
      have blocked : stepInTurn env.unordered m s e = false := by
        have h0 := hf (.strand s)
        simp only [stepAt, stepBy, hst'] at h0
        cases hb : stepInTurn env.unordered m s e with
        | false => rfl
        | true => rw [hb] at h0; simp at h0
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
    · exact produceStep_none (readsEnv_free free s) he
    · rfl
  | terminate =>
    simp only [stepAt]
    split
    · rfl
    · rfl

/-- What a true walk under the empty environment with every order open
proves when its test at each machine includes `checked`: under every
environment with every order open, no machine an execution reaches has a
stuck strand; a machine an execution reaches at which no source steps is,
unless the host ended the execution, one the walk reaches at which no source
steps; every machine an execution reaches is one the walk reaches or the
host's termination of one; and from every machine an execution reaches,
some sequence of steps ends where no source has a step. -/
theorem walk_safe {c : C} {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α} {m₀ : Machine P}
    (hw : walk c ({} : Env).unordered node carry leaf n a m₀ = true)
    (hnode : ∀ x, node x = true → checked c x = true)
    (env : Env) :
    (∀ m, Reaches c env.unordered m₀ m → ∀ s why, stepStrand c env.unordered m s ≠ .stop (.stuck why)) ∧
      (∀ m, Reaches c env.unordered m₀ m → Final c env.unordered m → m.endedByHost = false →
        Reaches c ({} : Env).unordered m₀ m ∧ Final c ({} : Env).unordered m) ∧
      (∀ m, Reaches c env.unordered m₀ m →
        Reaches c ({} : Env).unordered m₀ m ∨
          ∃ x, Reaches c ({} : Env).unordered m₀ x ∧ stepAt c env.unordered x .terminate = some m) ∧
      (∀ m, Reaches c env.unordered m₀ m →
        ∃ m', Reaches c env.unordered m m' ∧ Final c env.unordered m') := by
  have parts := fun x hx => checked_parts x (hnode x hx)
  have reach := fun m (hr : Reaches c env.unordered m₀ m) =>
    reaches_empty (env := env) hw (fun x hx => (parts x hx).1) hr
  refine ⟨?_, ?_, reach, ?_⟩
  · intro m hr s why
    rcases reach m hr with hm | ⟨x, _, ht⟩
    · have hn := parts m (walk_reaches hw hm)
      rw [stepStrand_envFree (env₂ := ({} : Env)) hn.1 s]
      exact stepStrand_not_stuck hn.2.1 s why
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (terminate_shape ht).1
      intro hs
      simp [stepStrand, hv] at hs
  · intro m hr hf hb
    rcases reach m hr with hm | ⟨x, _, ht⟩
    · refine ⟨hm, ?_⟩
      have hn := parts m (walk_reaches hw hm)
      cases he : m.ended with
      | none => exact final_empty hn.1 hn.2.2.1 he hf
      | some v => exact final_of_ended (by simp [he])
    · rw [(terminate_shape ht).2.1] at hb
      cases hb
  · intro m hr
    obtain ⟨w, hp⟩ := reaches_iff_path.mp hr
    refine ends_of_bounded (B := n + 1) (fun w' m' hp' => ?_) _ w m (Nat.le_refl _) hp
    rcases path_empty hw (fun x hx => (parts x hx).1) (Confluence.Path.nil _) hp' with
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
