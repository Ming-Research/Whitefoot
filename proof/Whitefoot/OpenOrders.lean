module

public import Whitefoot.Walk
public import Whitefoot.Determinism
public import Whitefoot.Concurrency

/-!
# Opening orders across a guard decision

Opening orders preserves an ordinary step. A true guard whose turn has
not arrived releases its reservation instead of publishing. Record that
decision at the first differing step, along with both raw results. In
particular the open result includes a shared effect, so the argument for
inner steps is unchanged.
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

/-- The only discrepancy is a true answer, returned to the active
attempt out of turn. Both results use the same post-cleanup machine. -/
def DelayedGuard (order : List StrandId) (attempt : Option (GuardAttempt P))
    (closed opened : StrandStep P) : Prop :=
  ∃ (g : GuardAttempt P) (m : Machine P) (st : Strand P) (eff : List Effect) (published : Machine P), attempt = some g ∧
    (order[m.shared + eff.count Effect.shared]?).all (· == g.origin) = false ∧
    closed = settleGuard order eff m st g true ∧
    opened = settleGuard [] eff m st g true ∧
    opened = .next published (eff ++ [.shared])

private theorem resume_open (order : List StrandId) (eff : List Effect) (m : Machine P)
    (t : Strand P) (ds : List Place) :
    resumeCaller order eff m t ds = resumeCaller [] eff m t ds ∨
      DelayedGuard order t.attempt (resumeCaller order eff m t ds) (resumeCaller [] eff m t ds) := by
  unfold resumeCaller
  cases t.attempt with
  | none => exact .inl rfl
  | some g =>
    dsimp only
    split
    · split <;> try exact .inl rfl
      unfold finishGuard
      cases evalTest t.holding (g.header.test []) m.store [] with
      | error => exact .inl rfl
      | ok pair =>
        obtain ⟨answer, reads⟩ := pair
        let v := ({ m with store := m.store.setRoot g.result none } : Machine P).emit t.id (g.resultEvents reads)
        cases answer with
        | false => exact .inl rfl
        | true =>
          cases turn : (order[v.shared + eff.count Effect.shared]?).all (· == g.origin) with
          | false =>
            right
            let pub := (v.emit t.id (g.header.effects g.target)).setStrand
              {t with attempt := none, readOnly := g.header.readOnly}
            refine ⟨g, v, t, eff, pub, rfl, turn, rfl, rfl, ?_⟩
            change settleGuard [] eff v t g true = .next pub (eff ++ [.shared])
            simp only [settleGuard, List.getElem?_nil, Option.all, Bool.and_true, ↓reduceIte]
            all_goals rfl
          | true =>
            left
            change settleGuard order eff v t g true = settleGuard [] eff v t g true
            simp [settleGuard, turn]
    · exact .inl rfl

private theorem control_open (env : Env) (m : Machine P) (t : Strand P)
    (f : Frame P) (fs : List (Frame P)) (ctl : Control P) (as : List Access) (eff : List Effect) :
    applyControl env m t f fs ctl as eff = applyControl env.unordered m t f fs ctl as eff ∨
    DelayedGuard env.inputs.sharedOrder t.attempt (applyControl env m t f fs ctl as eff)
      (applyControl env.unordered m t f fs ctl as eff) := by
  cases ctl <;> try exact .inl rfl
  simp only [applyControl]
  repeat' first | exact .inl rfl | exact resume_open _ _ _ _ _ | split

theorem stepStrand_open_cases {env : Env} {m : Machine P} {s : StrandId}
    (hx : m.exhausted env = false) :
    stepStrand c env m s = stepStrand c env.unordered m s ∨
    ∃ t, m.strand? s = some t ∧ DelayedGuard env.inputs.sharedOrder t.attempt
      (stepStrand c env m s) (stepStrand c env.unordered m s) := by
  simp only [stepStrand, hx, exhausted_unordered, Bool.false_eq_true, ite_false]
  split <;> try exact .inl rfl
  split <;> try exact .inl rfl
  rename_i t found
  split <;> try exact .inl rfl
  split <;> try exact .inl rfl
  split <;> try exact .inl rfl
  simp only [rowStep]
  split <;> try exact .inl rfl
  split <;> try exact .inl rfl
  refine Or.imp_right ?_ (control_open env _ _ _ _ _ _ _)
  intro diff
  exact ⟨t, by first | exact found | rfl, diff⟩

theorem stepStrand_unordered_of_not_exhausted {env : Env} {m : Machine P} {s : StrandId}
    (hx : m.exhausted env = false) (plain : ∀ t, m.strand? s = some t → t.attempt = none) :
    stepStrand c env m s = stepStrand c env.unordered m s := by
  rcases stepStrand_open_cases (c := c) (s := s) hx with eq | ⟨t, ht, _, _, _, _, _, active, _⟩
  · exact eq
  · rw [plain t ht] at active
    contradiction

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

def DelayedAt (c : C) (env : Env) (m : Machine P) (src : StepSource) : Prop :=
  ∃ s t, src = .strand s ∧ m.strand? s = some t ∧ DelayedGuard env.inputs.sharedOrder
    t.attempt (stepStrand c env m s) (stepStrand c env.unordered m s)

/-- Opening the orders either replays the step or exposes its delayed publication. -/
theorem stepBy_open {env : Env} {m n : Machine P} {s : StrandId}
    (h : stepBy c env m s = some n) : stepBy c env.unordered m s = some n ∨ DelayedAt c env m (.strand s) := by
  unfold stepBy at h ⊢
  cases hs : stepStrand c env m s with
  | next m' e =>
    rw [hs] at h
    by_cases delay : DelayedAt c env m (.strand s)
    · exact .inr delay
    have eq := (stepStrand_open_cases (c := c) (s := s) (not_exhausted_of_next hs)).resolve_right
      (fun ⟨t, ht, diff⟩ => delay ⟨s, t, rfl, ht, diff⟩)
    left
    rw [← eq, hs]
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

theorem openOrdersAllowEveryStep (C P : Type) [Code C P] (c : C) (env : Env)
    (m n : Machine P) (a : StepSource) (h : stepAt c env m a = some n) :
    stepAt c env.unordered m a = some n ∨ DelayedAt c env m a := by
  have hx := stepAt_unexhausted h
  have hm : m.hostMay env.unordered = m.hostMay env := by
    simp only [Machine.hostMay, hx, exhausted_unordered]
  cases a with
  | strand s => exact stepBy_open h
  | host s =>
    left
    have h' : (if m.hostMay env = true then produceStep env m s else none) = some n := h
    show (if m.hostMay env.unordered = true then produceStep env.unordered m s else none) = some n
    rw [hm]
    split at h'
    · rw [ite_eq_left ‹_›]
      exact produceStep_open h'
    · cases h'
  | terminate =>
    left
    have h' : (if m.hostMay env = true then terminateStep env m else none) = some n := h
    show (if m.hostMay env.unordered = true then terminateStep env.unordered m else none) = some n
    rw [hm]
    exact h'

/-- Replay up to the first delayed guard, retaining the original suffix. -/
theorem reaches_unordered {env : Env} {m n : Machine P} (h : Reaches c env m n) :
    Reaches c env.unordered m n ∨
    ∃ a b src, Reaches c env.unordered m a ∧ DelayedAt c env a src ∧
      stepAt c env a src = some b ∧ Reaches c env b n := by
  induction h with
  | refl m => exact .inl (.refl m)
  | step m u n s hs rest ih =>
    rcases openOrdersAllowEveryStep _ _ c env m u s hs with replay | delay
    · rcases ih with done_ | ⟨a, b, src, early, later⟩
      · exact .inl (.step _ _ _ s replay done_)
      · exact .inr ⟨a, b, src, .step _ _ _ s replay early, later⟩
    · exact .inr ⟨m, u, s, .refl _, delay, hs, rest⟩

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
  have eq := (stepStrand_open_cases (c := c) (s := s) hx).resolve_right (by
    rintro ⟨_, _, _, _, _, eff, _, _, _, _, _, publish⟩
    rw [hs] at publish
    have effects := (StrandStep.next.inj publish).2
    rw [effects] at hinner
    simp at hinner)
  rw [eq, hs]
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
