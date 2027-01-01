module

public import Whitefoot.ConcurrencyProof.StrandSteps
public import Whitefoot.FactsClosure
public import Whitefoot.Determinism

/-! # Exhaustion on paths to a strict predecessor (EXEC-8)

A running machine that can still step bounds every earlier count of each
strand. Removing exhaustion can add paths elsewhere, but every path to this
machine has room at each step. -/

@[expose] public section

namespace Kernel.PrefixRoom

variable {C P : Type} [Code C P] {c : C} {env : Env} {u v m : Machine P} {src : StepSource}

/-- The counters already passed and the current counter of each live strand. -/
def Room (env : Env) (m : Machine P) : Prop :=
  ∀ s t, m.strand? s = some t → ∀ i, i < t.steps ∨ i = t.steps ∧ t.completed = false →
    env.exhaust s i = false

theorem Room.clear (room : Room env u) (reach : Reaches c env.noExhaustion (Machine.start c) u) :
    u.exhausted env = false := by
  simp only [Machine.exhausted, List.any_eq_false]
  intro t mem
  cases done : t.completed with
  | true => simp
  | false =>
    have clear := room t.id t (strand?_of_nodup (StrandSteps.steady reach).2 mem) t.steps (.inr ⟨rfl, done⟩)
    simp [clear]

theorem live (step : stepAt c env u src = some v) : u.ended = none := by
  cases h : u.ended with
  | none => rfl
  | some _ => rw [endedTakesNoStep C P c env u src (by simp [h])] at step; cases step

/-- A surviving strand has the same counter and completion bit or took
one step. Host production changes its mode only. -/
private theorem changeOf {s : StrandId} {t : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (running : v.ended = none) (get : u.strand? s = some t) :
    ∃ x, v.strand? s = some x ∧
      (x.steps = t.steps ∧ x.completed = t.completed ∨ x.steps = t.steps + 1 ∧ t.completed = false) := by
  by_cases other : s ≠ src.concerns
  · exact ⟨t, StrandSteps.otherKeeps reach step get other, .inl ⟨rfl, rfl⟩⟩
  have eq : s = src.concerns := Classical.byContradiction other
  subst s
  cases src with
  | terminate =>
    obtain ⟨_, ended, _⟩ := stepAt_terminate step
    rw [running] at ended
    cases ended
  | strand y =>
    change stepBy c env u y = some v at step
    rcases StrandSteps.ownCount reach (s := y) step get with ended | ⟨x, found, more⟩
    · simp [running] at ended
    · obtain ⟨_, _, raw⟩ := stepBy_next (s := y) step
      obtain ⟨z, look, active⟩ := (stepStrand_next_shape raw).2.1
      obtain rfl := Option.some.inj (look.symm.trans get)
      exact ⟨x, found, .inr ⟨more, active⟩⟩
  | host y =>
    change u.strand? y = some t at get
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    rename_i x hx
    have same : x = t := Option.some.inj (hx.symm.trans get)
    subst t
    split at step <;> try contradiction
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i w made
    unfold produce at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => contradiction
    | ok b =>
      change (Except.ok (b.markHost u.trace.size) : Except String (Machine P)) = .ok w at made
      cases made
      cases step
      have kept : (b.markHost u.trace.size).strand? y = some x := by
        change b.strands.find? (·.id == y) = some x
        rw [writePairs_strands hpairs, Machine.emit_strands]
        exact get
      have ident := strand?_id get
      exact ⟨_, FrameStep.strand?_setStrand_self _ ident kept, .inl ⟨rfl, rfl⟩⟩

private theorem fresh (step : stepAt c env u src = some v) : FreshSteps u v := by
  have host : HostWalk src.concerns (FreshSteps (P := P)) := {
    mark := fun h => h
    produced := fun _ h get _ _ => by
      have ident := strand?_id get
      exact h.set get ident
    hostEnded := fun h => h }
  exact (freshWalk c env src.concerns).source host (FreshSteps.refl u) step

private def Passed (env : Env) (m : Machine P) : Prop :=
  ∀ s t, m.strand? s = some t → ∀ i < t.steps, env.exhaust s i = false

private theorem roomOf (past : Passed env u) (step : stepAt c env u src = some v) : Room env u := by
  intro s t get i bound
  rcases bound with lt | ⟨rfl, active⟩
  · exact past _ _ get _ lt
  have calm := stepAt_unexhausted step
  simp only [Machine.exhausted, List.any_eq_false] at calm
  simpa [active, strand?_id get] using calm t (List.mem_of_find?_eq_some get)

private theorem passedAlong (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u m)
    (running : m.ended = none) (past : Passed env u) : Passed env m := by
  revert reach running past
  induction path with
  | refl => exact fun _ _ past => past
  | step a b d who edge rest ih =>
    intro reach running past
    have going : b.ended = none := by
      cases rest with
      | refl => exact running
      | step _ _ _ _ e _ => exact live e
    apply ih (reach.tail edge) running
    intro s x get i lt
    cases old : a.strand? s with
    | none => rw [fresh edge _ _ old get] at lt; omega
    | some t =>
      obtain ⟨z, found, same⟩ := changeOf reach edge going old
      obtain rfl := Option.some.inj (found.symm.trans get)
      rcases same with ⟨eq, _⟩ | ⟨eq, active⟩
      · exact past _ _ old i (by omega)
      by_cases under : i < t.steps
      · exact past _ _ old i under
      exact roomOf past edge _ _ old i (.inr ⟨by omega, active⟩)

/-- A strict predecessor supplies all the counters that a different
ordering leading to this same machine can test. -/
theorem room (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v) :
    Room env u := by
  refine roomOf ?_ step
  apply passedAlong (.refl _) reach (live step)
  intro s t get i lt
  have mem := List.mem_of_find?_eq_some get
  simp [Machine.start, Machine.startAt] at mem
  subst t
  exact False.elim (Nat.not_lt_zero i lt)

theorem restrict (reach : Reaches c env.noExhaustion (Machine.start c) u)
    (path : Reaches c env.noExhaustion u m) (going : m.ended = none) (bound : Room env m) :
    Room env u ∧ Reaches c env u m := by
  revert reach going bound
  induction path with
  | refl => exact fun _ _ bound => ⟨bound, .refl _⟩
  | step a b d who edge rest ih =>
    intro reach going bound
    have running : b.ended = none := by
      cases rest with
      | refl => exact going
      | step _ _ _ _ e _ => exact live e
    obtain ⟨next, onward⟩ := ih (reach.tail edge) going bound
    have here : Room env a := by
      intro s t get i h
      obtain ⟨x, found, diff⟩ := changeOf reach edge running get
      apply next _ _ found i
      rcases diff with ⟨eq, done⟩ | ⟨eq, _⟩
      · rwa [eq, done]
      · exact .inl (by omega)
    rw [stepAt_noExhaustion c env a who (here.clear reach)] at edge
    exact ⟨here, .step _ _ _ _ edge onward⟩

/-- Exhaustion at the endpoint permits no further turn in this environment. -/
theorem stopped (no : m.exhausted env = true) (c : C) (who : StepSource) :
    stepAt c env m who = none := by
  cases edge : stepAt c env m who with
  | none => rfl
  | some n => rw [stepAt_unexhausted edge] at no; cases no

#print axioms stopped
#print axioms room
#print axioms restrict

end Kernel.PrefixRoom
