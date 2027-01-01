module

public import Whitefoot.Walk
public import Whitefoot.Determinism
public import Whitefoot.Concurrency

/-!
# Steps with every order open: `OpenOrdersAllowEveryStep`

A strand's step reads its environment's orders only in `stepInTurn`, which
allows it or not; what it does reads only the implementation's choice, the
host outcomes, the input values and whether the trusted base reports
exhaustion (`applyControl`, `stepStrand`). Where the trusted base reports none
at the machine, the step under an environment is the step under the same
environment with every order open (`stepStrand_unordered_of_not_exhausted`).
With every order open, every order names every strand, and the host's
termination, which opening the orders keeps, takes no place a step in turn
under the environment took, so that step is in turn (`stepInTurn_open`). The
host's production of an outcome is in turn the same way
(`produceStep_open`), and its termination reads only the termination the
inputs give. So a step the inputs allow is allowed, to the same machine, with
every order open (`openOrdersAllowEveryStep`), and an execution under inputs
is one with every order open (`reaches_unordered`).

A step whose effects are all inner is in turn under every order
(`stepInTurn_inner`), so a strand with such a step steps under every
environment whose trusted base reports no exhaustion (`stepBy_some_of_inner`):
no order makes a machine with one final.
-/

@[expose] public section


namespace Kernel

variable {C P : Type} [Code C P] {c : C}

/-- A strand's next step that gives a machine was taken where the trusted
base reports no exhaustion. -/
theorem not_exhausted_of_next {env : Env} {m m' : Machine P} {s : StrandId} {e : List Effect}
    (h : stepStrand c env m s = .next m' e) : m.exhausted env = false := by
  cases hx : m.exhausted env with
  | false => rfl
  | true =>
    exfalso
    cases he : m.ended with
    | some _ => simp [stepStrand, he] at h
    | none =>
      cases hst : m.strand? s with
      | none => simp [stepStrand, he, hst] at h
      | some st =>
        cases hc : st.completed with
        | true => simp [stepStrand, he, hst, hc] at h
        | false => simp [stepStrand, he, hst, hc, hx] at h

/-- Where the trusted base reports no exhaustion at the machine, a strand's
next step is the same with every order open: nothing but `stepInTurn` reads
the orders. -/
theorem stepStrand_unordered_of_not_exhausted {env : Env} {m : Machine P} {s : StrandId}
    (hx : m.exhausted env = false) : stepStrand c env m s = stepStrand c env.unordered m s := by
  cases he : m.ended with
  | some _ => simp [stepStrand, he]
  | none =>
    cases hst : m.strand? s with
    | none => simp [stepStrand, he, hst]
    | some st =>
      cases hc : st.completed with
      | true => simp [stepStrand, he, hst, hc]
      | false =>
        simp only [stepStrand, he, hst, hc, hx, exhausted_unordered, Bool.false_eq_true, ite_false]
        all_goals rfl

/-- An effect the inputs give its turn is in turn with every order open: the
open orders name every strand, and the host's termination took no place the
effect takes. -/
theorem inTurn_open {env : Env} {m : Machine P} {s : StrandId} {k : Nat} {x : Effect}
    (h : inTurn env m s k x = true) : inTurn env.unordered m s k x = true := by
  refine inTurn_unordered env m s k x fun hx => ?_
  subst hx
  simp only [inTurn, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- A step the inputs give its turn is in turn with every order open. -/
theorem stepInTurn_open {env : Env} {m : Machine P} {s : StrandId} {e : List Effect}
    (h : stepInTurn env m s e = true) : stepInTurn env.unordered m s e = true := by
  unfold stepInTurn at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro i hi
  have hi' := h i hi
  split
  · next x hx =>
    simp only [hx] at hi'
    exact inTurn_open hi'
  · rfl

/-- A strand's step the inputs allow is allowed, to the same machine, with
every order open. -/
theorem stepBy_open {env : Env} {m n : Machine P} {s : StrandId}
    (h : stepBy c env m s = some n) : stepBy c env.unordered m s = some n := by
  unfold stepBy at h ⊢
  cases hs : stepStrand c env m s with
  | next m' e =>
    rw [hs] at h
    rw [← stepStrand_unordered_of_not_exhausted (not_exhausted_of_next hs), hs]
    dsimp only at h ⊢
    split at h
    · rename_i ht
      rw [ite_eq_left (stepInTurn_open ht)]
      exact h
    · cases h
  | stop _ => rw [hs] at h; cases h
  | completed => rw [hs] at h; cases h
  | absent => rw [hs] at h; cases h

/-- The host's production of an outcome the inputs allow is allowed, to the
same machine, with every order open: the outcome and the writes are the
inputs', which opening the orders keeps. -/
theorem produceStep_open {env : Env} {m n : Machine P} {s : StrandId}
    (h : produceStep env m s = some n) : produceStep env.unordered m s = some n := by
  cases hst : m.strand? s with
  | none => simp [produceStep, hst] at h
  | some st =>
    cases hm : st.mode with
    | host k dest writes next produced =>
      cases produced with
      | some _ => simp [produceStep, hst, hm] at h
      | none =>
        simp only [produceStep, hst, hm] at h ⊢
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          rw [ite_eq_left (by simp only [Bool.and_eq_true]; exact ⟨hc.1, stepInTurn_open hc.2⟩)]
          exact h
        · cases h
    | _ => simp [produceStep, hst, hm] at h

theorem openOrdersAllowEveryStep : OpenOrdersAllowEveryStep := by
  intro C P _ c env m n a h
  have hx := stepAt_unexhausted h
  have hm : m.hostMay env.unordered = m.hostMay env := by
    simp only [Machine.hostMay, hx, exhausted_unordered]
  cases a with
  | strand s => exact stepBy_open h
  | host s =>
    have h' : (if m.hostMay env = true then produceStep env m s else none) = some n := h
    show (if m.hostMay env.unordered = true then produceStep env.unordered m s else none) = some n
    rw [hm]
    split at h'
    · rw [ite_eq_left ‹_›]
      exact produceStep_open h'
    · cases h'
  | terminate =>
    have h' : (if m.hostMay env = true then terminateStep env m else none) = some n := h
    show (if m.hostMay env.unordered = true then terminateStep env.unordered m else none) = some n
    rw [hm]
    exact h'

/-- An execution under inputs is one with every order open. -/
theorem reaches_unordered {env : Env} {m n : Machine P} (h : Reaches c env m n) :
    Reaches c env.unordered m n := by
  induction h with
  | refl m => exact Reaches.refl m
  | step m m' m'' s hs _ ih => exact Reaches.step m m' m'' s (openOrdersAllowEveryStep _ _ c env m m' s hs) ih

/-- A step whose effects are all inner is in turn under every order. -/
theorem stepInTurn_inner (env : Env) (m : Machine P) (s : StrandId) {e : List Effect}
    (h : e.all (· == .inner) = true) : stepInTurn env m s e = true := by
  unfold stepInTurn
  rw [List.all_eq_true]
  intro i _
  split
  · next x hx =>
    have hmem : x ∈ e := List.mem_of_getElem? hx
    have hinner : x = .inner := by simpa using List.all_eq_true.mp h x hmem
    subst hinner
    rfl
  · rfl

/-- Where the trusted base reports no exhaustion, a strand whose next step
with every order open gives a machine and only inner effects takes that
step under the environment. -/
theorem stepBy_some_of_inner {env : Env} {m m' : Machine P} {s : StrandId} {e : List Effect}
    (hno : NoExhaustion env) (hs : stepStrand c env.unordered m s = .next m' e)
    (hinner : e.all (· == .inner) = true) : stepBy c env m s = some (commit m' e) := by
  have hx : m.exhausted env = false := by
    cases hx : m.exhausted env with
    | false => rfl
    | true =>
      simp only [Machine.exhausted, List.any_eq_true] at hx
      obtain ⟨x, _, hxe⟩ := hx
      have hz : env.exhaust x.id x.steps = false := hno _ _
      simp [hz] at hxe
  unfold stepBy
  rw [stepStrand_unordered_of_not_exhausted hx, hs]
  dsimp only
  rw [ite_eq_left (stepInTurn_inner env m s hinner)]

/-- Under an environment whose trusted base reports no exhaustion, a machine
with a strand whose next step with every order open gives only inner effects
is not final. -/
theorem not_final_of_inner {env : Env} {m m' : Machine P} {s : StrandId} {e : List Effect}
    (hno : NoExhaustion env) (hs : stepStrand c env.unordered m s = .next m' e)
    (hinner : e.all (· == .inner) = true) : ¬ Final c env m := by
  intro hf
  have : stepBy c env m s = none := hf (.strand s)
  rw [stepBy_some_of_inner hno hs hinner] at this
  cases this

end Kernel
