module

public import Whitefoot.ConcurrencyProof.IndependentReads
public import Whitefoot.ConcurrencyProof.StepEvents
public import Whitefoot.ConcurrencyProof.StepOrders
public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.WalkChoice

/-!
# The turns two steps of one machine take (#779)

Two steps the inputs allow at one machine, within the orders, by different
strands, take no effect of one kind both: the place such an effect takes names
one origin, and no two strands run in one (`exclusive`). So each step finds the
counts of the effects it takes as they were after the other, and is in its
turn there where it was in turn before (`turnKept`).

A step the host's termination does not make is the same step where the host
never terminates the execution, with every order open
(`stepAt_unterminated`), so the two steps are taken there first, where every
effect is in turn, and `turnKept` leads back to the inputs.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.TakenTurns

open StepCounts StepOrders

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n ma mb b : Machine P} {x y : StepSource}
  {s t : StrandId} {es : List Effect} {z : Effect}

/-! ## The execution the host does not terminate -/

theorem raw_unterminated (c : C) (env : Env) (m : Machine P) (s : StrandId) :
    stepStrand c env.unterminated.unordered m s = stepStrand c env.unordered m s := by
  have same : m.exhausted env.unterminated.unordered = m.exhausted env.unordered := rfl
  unfold stepStrand
  (rw [same]) <;> rfl

theorem free (env : Env) (m : Machine P) (s : StrandId) (es : List Effect) :
    stepInTurn env.unterminated.unordered m s es = true :=
  stepInTurn_free (e₀ := env.unterminated) rfl m s es

theorem raw_step (step : stepAt c env.unordered m (.strand s) = some n) :
    ∃ b es, stepStrand c env.unordered m s = .next b es ∧ n = commit b es := by
  have step : stepBy c env.unordered m s = some n := step
  obtain ⟨b, es, raw⟩ := stepBy_next step
  refine ⟨b, es, raw, ?_⟩
  simp only [stepBy, raw] at step
  split at step
  · exact (Option.some.inj step).symm
  · cases step

/-- A step other than the host's termination is the same step where the host
never terminates the execution. -/
theorem stepAt_unterminated (step : stepAt c env.unordered m x = some n) (live : x ≠ .terminate) :
    stepAt c env.unterminated.unordered m x = some n := by
  cases x with
  | strand s =>
    obtain ⟨b, es, raw, rfl⟩ := raw_step step
    show stepBy c env.unterminated.unordered m s = some _
    unfold stepBy
    rw [raw_unterminated, raw]
    dsimp only
    rw [free]
    rfl
  | host s =>
    have may : m.hostMay env.unterminated.unordered = m.hostMay env.unordered := rfl
    simp only [stepAt] at step ⊢
    rw [may]
    split at step
    · rename_i open'
      rw [ite_eq_left open']
      exact produceStep_of_turn (env := env) (env' := env.unterminated.unordered) rfl rfl (free env m s _) step
    · cases step
  | terminate => exact absurd rfl live

/-- An execution that has not ended is one the host has not terminated. -/
theorem reaches_unterminated {k : Machine P} (reach : Reaches c env.unordered k m) (going : m.ended = none) :
    Reaches c env.unterminated.unordered k m := by
  induction reach with
  | refl => exact .refl _
  | step m m₁ m₂ s h r ih =>
    refine .step _ _ _ s (stepAt_unterminated h ?_) (ih going)
    rintro rfl
    have over := StepSquare.stops h
    have same := reaches_from_ended r (Option.isSome_iff_ne_none.mpr over)
    rw [same] at going
    exact over going

/-! ## The places of the orders -/

/-- How many effects of a kind the execution has taken. -/
def taken (m : Machine P) : Effect → Nat
  | .inner => 0
  | .shared => m.shared
  | .host => m.hostDone
  | .handleEnd o => endedOf m o
  | .ending => m.ends

/-- The order the inputs give the effects of a kind. -/
def order (env : Env) : Effect → List StrandId
  | .inner => []
  | .shared => env.inputs.sharedOrder
  | .host => env.inputs.hostOrder
  | .handleEnd o => env.inputs.handleEndOrder o
  | .ending => env.inputs.firstEnd

theorem taken_covered (h : OrdersCover env m) (z : Effect) : taken m z ≤ (order env z).length := by
  cases z with
  | inner => exact Nat.zero_le _
  | shared => exact h.1
  | host => exact h.2.1
  | ending => exact h.2.2.1
  | handleEnd o =>
    show endedOf m o ≤ _
    cases look : m.obj? o with
    | none =>
      unfold endedOf
      rw [look]
      exact Nat.zero_le _
    | some ob =>
      rw [endedOf_of look]
      exact h.2.2.2 o ob (Machine.mem_of_obj? look)

theorem taken_commit (h : Tally s m b es) (hz : z ≠ .inner) : taken (commit b es) z = taken m z + es.count z := by
  cases z with
  | inner => exact absurd rfl hz
  | shared => exact congrArg (· + es.count .shared) h.shared
  | host => exact congrArg (· + es.count .host) h.host
  | ending => exact congrArg (· + es.count .ending) h.ends
  | handleEnd o => exact h.objects o

/-- Each effect of a step in turn is in turn at its place. -/
theorem turn_at (turn : stepInTurn env m s es = true) {k : Nat} (hk : k < es.count z) :
    inTurn env m s k z = true := by
  obtain ⟨j, hj, hc⟩ := IndependentReads.nth_of_lt hk
  unfold stepInTurn at turn
  rw [List.all_eq_true] at turn
  have was := turn j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
  simp only [hj, hc] at was
  exact was

theorem turn_of (each : ∀ z k, k < es.count z → inTurn env m s k z = true) : stepInTurn env m s es = true := by
  unfold stepInTurn
  rw [List.all_eq_true]
  intro i _
  split
  · rename_i z hz
    exact each z _ (count_take_lt hz)
  · rfl

/-- An effect in turn within its order takes a place that names the strand's
origin. -/
theorem turn_names (h : inTurn env m s 0 z = true) (hz : z ≠ .inner) (old : ∀ o, z = .handleEnd o → m.obj? o ≠ none)
    (room : taken m z < (order env z).length) : (order env z)[taken m z]? = some (m.originOf s) := by
  have named : namesNext (m.originOf s) (order env z)[taken m z]? = true := by
    cases z with
    | inner => exact absurd rfl hz
    | shared => exact h
    | host =>
      simp only [inTurn, Bool.and_eq_true] at h
      exact h.1
    | ending => exact h
    | handleEnd o =>
      cases look : m.obj? o with
      | none => exact absurd look (old o rfl)
      | some ob =>
        simp only [inTurn, look] at h
        simp only [taken, endedOf_of look]
        exact h
  rw [List.getElem?_eq_getElem room] at named ⊢
  exact congrArg some (beq_iff_eq.mp named)

/-- An effect in turn at one machine is in turn at another that has taken as
many of its kind, where the strand runs in the same origin. -/
theorem turn_moved {k : Nat} (h : inTurn env m s k z = true) (origin : n.originOf s = m.originOf s)
    (same : taken n z = taken m z) (old : ∀ o, z = .handleEnd o → m.obj? o = none → n.obj? o = none) :
    inTurn env n s k z = true := by
  cases z with
  | inner => rfl
  | shared =>
    simp only [inTurn] at h ⊢
    rw [origin, show n.shared = m.shared from same]
    exact h
  | host =>
    simp only [inTurn] at h ⊢
    rw [origin, show n.hostDone = m.hostDone from same]
    exact h
  | ending =>
    simp only [inTurn] at h ⊢
    rw [origin, show n.ends = m.ends from same]
    exact h
  | handleEnd o =>
    cases look : n.obj? o with
    | none => simp only [inTurn, look]
    | some ob =>
      cases was : m.obj? o with
      | none =>
        rw [old o rfl was] at look
        cases look
      | some ob' =>
        simp only [inTurn, look, was] at h ⊢
        have same : endedOf n o = endedOf m o := same
        rw [endedOf_of look, endedOf_of was] at same
        rw [origin, same]
        exact h

/-! ## Two steps in their turns -/

/-- What a step in turn takes, by its events. -/
theorem takes (reach : Reaches c env.unordered (Machine.start c) m) (step : stepAt c env m x = some n)
    (live : x ≠ .terminate) :
    (∀ z, z ≠ .inner → taken n z = taken m z + (stepEvents m n).countP (ordered z)) ∧
      (∀ z k, z ≠ .inner → k < (stepEvents m n).countP (ordered z) → inTurn env m x.concerns k z = true) ∧
      ∃ st, m.strand? x.concerns = some st := by
  have hr := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  obtain ⟨b, es, rfl, t, _, turn⟩ := stepTally hr step live
  obtain ⟨new, tr, each⟩ := orderedEvents t
  have events : stepEvents m (commit b es) = new := stepEvents_append (n := commit b es) tr
  rw [events]
  refine ⟨fun z hz => ?_, fun z k hz hk => turn_at turn (by rw [← (each z hz).1]; exact hk), ?_⟩
  · rw [(each z hz).1]
    exact taken_commit t hz
  · rcases StepEvents.after step with ⟨st, here, _⟩ | ⟨e, _⟩
    · exact ⟨st, here⟩
    · exact absurd e live

/-- Two steps in turn, within the orders, by different strands, take no effect
of one kind both. -/
theorem exclusive (reach : Reaches c env.unordered (Machine.start c) m)
    (hx : stepAt c env m x = some ma) (hy : stepAt c env m y = some mb) (livex : x ≠ .terminate)
    (livey : y ≠ .terminate) (cx : OrdersCover env ma) (ne : x.concerns ≠ y.concerns)
    (hz : z ≠ .inner) (old : ∀ o, z = .handleEnd o → m.obj? o ≠ none)
    (px : 0 < (stepEvents m ma).countP (ordered z)) : (stepEvents m mb).countP (ordered z) = 0 := by
  refine Nat.eq_zero_of_not_pos fun py => ne ?_
  obtain ⟨tx, ux, sx, hsx⟩ := takes reach hx livex
  obtain ⟨ty, uy, sy, hsy⟩ := takes reach hy livey
  have rx : taken m z < (order env z).length := by
    have := taken_covered cx z
    rw [tx z hz] at this
    omega
  have nx := turn_names (ux z 0 hz px) hz old rx
  have ny := turn_names (uy z 0 hz py) hz old rx
  exact StrandOrigins.runningApart reach hsx hsy (Option.some.inj (nx.symm.trans ny))

/-- A step in turn is in turn after another, where it is a step with as many
effects of each kind once no order holds it and the host does not terminate
the execution. -/
theorem turnKept (calm : env.exhaust = Exhaust.never) (reach : Reaches c env.unordered (Machine.start c) m)
    (hx : stepAt c env m x = some ma) (hy : stepAt c env m y = some mb) (livex : x ≠ .terminate)
    (livey : y ≠ .terminate) (cx : OrdersCover env ma) (ne : x.concerns ≠ y.concerns)
    (step : stepAt c env.unterminated.unordered mb x = some n)
    (same : ∀ z, (stepEvents mb n).countP (ordered z) = (stepEvents m ma).countP (ordered z))
    (origin : mb.originOf x.concerns = m.originOf x.concerns)
    (old : ∀ o, 0 < (stepEvents m ma).countP (ordered (.handleEnd o)) → m.obj? o = none → mb.obj? o = none) :
    stepAt c env mb x = some n := by
  have hr : mb.record = true :=
    (FrameStep.inv_reaches (reach.tail (openOrdersAllowEveryStep C P c env m mb y hy))
      (FrameStep.inv_start c)).record
  obtain ⟨_, ux, _⟩ := takes reach hx livex
  obtain ⟨ty, _, _⟩ := takes reach hy livey
  have turned : ∀ {b : Machine P} {es : List Effect}, Tally x.concerns mb b es → n = commit b es →
      stepInTurn env mb x.concerns es = true := by
    intro b es t e
    obtain ⟨new, tr, each⟩ := orderedEvents t
    have events : stepEvents mb n = new := by
      rw [e]
      exact stepEvents_append (n := commit b es) tr
    refine turn_of fun z k hk => ?_
    by_cases hz : z = .inner
    · subst hz
      rfl
    · rw [← (each z hz).1, ← events, same z] at hk
      have was := ux z k hz hk
      by_cases gone : ∃ o, z = .handleEnd o ∧ m.obj? o = none
      · obtain ⟨o, rfl, absent⟩ := gone
        have : mb.obj? o = none := old o (by omega) absent
        simp only [inTurn, this]
      · have there : ∀ o, z = .handleEnd o → m.obj? o ≠ none := fun o e absent => gone ⟨o, e, absent⟩
        have none_ := exclusive reach hx hy livex livey cx ne hz there (by omega)
        refine turn_moved was origin ?_ fun o e absent => absurd absent (there o e)
        rw [ty z hz, none_, Nat.add_zero]
  have quiet : mb.exhausted env = false := by
    unfold Machine.exhausted
    rw [calm]
    exact List.any_eq_false.mpr fun _ _ => by simp [Exhaust.never]
  cases x with
  | strand s =>
    have step : stepBy c env.unterminated.unordered mb s = some n := step
    obtain ⟨b, es, raw⟩ := stepBy_next step
    have e : n = commit b es := by
      simp only [stepBy, raw] at step
      split at step
      · exact (Option.some.inj step).symm
      · cases step
    have turn := turned (strandTally hr raw) e
    rw [raw_unterminated] at raw
    rw [e]
    exact stepBy_of_turn (env := env) (env' := env) rfl quiet raw turn
  | host s =>
    simp only [stepAt] at step ⊢
    split at step
    · rename_i may
      obtain ⟨b, e, t⟩ := produceTally hr step
      have may' : mb.hostMay env = true := by
        simp only [Machine.hostMay, Bool.and_eq_true] at may ⊢
        exact ⟨may.1, by rw [quiet]; rfl⟩
      rw [ite_eq_left may']
      exact produceStep_of_turn (env := env.unterminated) (env' := env) rfl rfl (turned t e) step
    · cases step
  | terminate => exact absurd rfl livex

end Kernel.TakenTurns
