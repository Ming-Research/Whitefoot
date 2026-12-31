module

public import Whitefoot.ConcurrencyProof.CommutingSteps
public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.ContextParts

/-! # A ready step beside a step that records no events -/

@[expose] public section


namespace Kernel.AccessComparison

open ForeignNames

variable {C P : Type} [Code C P] {c : C} {env : Env} {m p q : Machine P} {a b : StepSource}

structure Inputs (c : C) (env : Env) : Prop where
  values : StartArgsAreValues c
  guards : GuardsNameNoWord c
  rows : RowsNameTheirPlaces c env.unordered

structure Fork (c : C) (env : Env) (m p q : Machine P) (a b : StepSource) : Prop where
  inputs : Inputs c env
  reach : Reaches c env.unordered (Machine.start c) m
  free : ¬ Race m.trace
  left : stepAt c env.unordered m a = some p
  right : stepAt c env.unordered m b = some q
  live : a ≠ .terminate
  different : a ≠ b
  silent : stepEvents m q = []

theorem silent_running (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m b = some q) (quiet : stepEvents m q = []) : q.ended = none := by
  apply Classical.byContradiction
  intro ended
  obtain ⟨e, he, _⟩ := StepKeeps.endingEvent reach step (StepSquare.going step) ended
  simp [quiet] at he

private theorem stepping (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m a = some p) (live : a ≠ .terminate)
    (rows : RowsStayLocalIn c env p) :
    ∃ x, Stepping c env m a.concerns x a m p ∧ x.completed = false := by
  obtain ⟨x, _, move⟩ := StrandTrace.moves reach step live
  exact ⟨x, ⟨reach, move.before, joinsDone reach step live move.before, .refl m,
    reach, rfl, rfl, step, live, rows⟩, move.adds.active _ _ rfl move.before⟩

namespace Fork

variable (F : Fork c env m p q a b)
include F

theorem liveRight : b ≠ .terminate := by
  rintro rfl
  exact StepSquare.stops F.right (silent_running F.reach F.right F.silent)

/-- The two strands run apart, and each takes its step at the machine. -/
theorem pair : ∃ x y, Stepping c env.unordered m a.concerns x a m p ∧
    Stepping c env.unordered m b.concerns y b m q ∧ Two c env.unordered m a.concerns b.concerns x y := by
  have rows := F.inputs.rows m p a F.reach F.free F.left
  obtain ⟨x, X, active⟩ := stepping F.reach F.left F.live rows
  obtain ⟨y, Y, active'⟩ := stepping F.reach F.right F.liveRight
    (F.inputs.rows m q b F.reach F.free F.right)
  have ne := CommutingSteps.concerned F.reach F.left F.right F.live F.liveRight F.different
  exact ⟨x, y, X, Y,
    ⟨F.reach, MemberRestriction.localRows (.step _ _ _ _ F.left (.refl _)) rows, ne,
      MemberBeside.separatedTogether F.reach F.left F.live F.right F.liveRight ne,
      X.look, Y.look, active, active'⟩⟩

/-- An activation above the origin the one strand runs in, on its side of each
context, is none the other's step compares. -/
theorem spared {act : ActId} (pre : act.1 <+: m.originOf a.concerns)
    (iso : ∀ d, d ≠ [] → IsContext m d → (d <+: a.concerns ↔ d <+: act.1)) :
    act ∉ m.stepActs q b.concerns := by
  obtain ⟨_, _, _, Y, T⟩ := F.pair
  exact fun hit => T.symm.near (Y.compared hit) pre iso

theorem beside : IndependentReads.Beside c env.unordered a b m q m p q ∧
    ∀ e ∈ stepEvents m p, e.kind ≠ .start b.concerns := by
  obtain ⟨x, y, X, Y, T⟩ := F.pair
  have active' : y.completed = false := T.going'
  have ne := T.ne
  have names : ∀ e ∈ stepEvents m p, ∀ act ∈ m.stepActs q b.concerns, ∀ name,
      ¬ e.names (.binding act name) :=
    fun _ he _ h _ => X.foreign T.symm F.inputs.values he (Y.compared h)
  refine ⟨⟨F.reach, F.right, .inl ⟨rfl, rfl⟩, F.left, F.live, ne, ?_, ?_,
    ⟨?_, ?_⟩, ?_, names, ?_⟩, fun _ he kind => X.starts he kind ⟨y, Y.look⟩⟩
  · simp [F.silent]
  · simp [F.silent]
  · intro g guard z hz act mem name root
    obtain ⟨_, _, point, _⟩ := StepsPass.guardPoint F.inputs.guards F.reach F.left guard
    obtain ⟨e, he, kind⟩ := point.read hz
    exact names e he act mem name (StepsPass.names_access kind root)
  · intro e he
    change e ∈ stepEvents m q at he
    simp [F.silent] at he
  · intro e he kind
    obtain ⟨z, look, done⟩ := X.ends he kind
    obtain rfl := Option.some.inj (Y.look.symm.trans look)
    exact Bool.false_ne_true (active'.symm.trans done)
  · simp [F.silent]

/-- Replaying the left step needs no step after its result. -/
theorem replay : ∃ r, StepSquare.Side Eq c env a m p q r := by
  apply StepSquare.side frameRepeats F.reach (F.reach.tail F.right) F.left
  apply IndependentReads.independentReads F.beside.1
  · simp [F.silent]
  · have host := (stepCountsFromEvents C P c env.unordered m q b F.reach F.right).2.1
    simp [F.silent] at host
    simp [host]

theorem independent (running : p.ended = none) :
    (stepLabelOf m p a).Independent (stepLabelOf m q b) := by
  obtain ⟨H, starts⟩ := F.beside
  have plain : ∀ g, (stepLabelOf m q b).guard ≠ some g := by
    intro g guard
    obtain ⟨_, _, point, _⟩ := StepsPass.guardPoint F.inputs.guards F.reach F.right guard
    obtain ⟨e, he, _⟩ := point.effect
    simp [F.silent] at he
  refine ⟨H.ne, H.apart, ?_, H.spares, ⟨fun g h => (plain g h).elim, ?_⟩, H.words⟩
  · intro e he d hd
    change d ∈ stepEvents m q at hd
    simp [F.silent] at hd
  · intro e he
    refine ⟨starts e he, H.joinsNot e he, ReorderEvents.runningEvents F.reach F.left F.live running e he,
      fun g h => (plain g h).elim, H.names e he, ?_⟩
    intro d hd
    change d ∈ stepEvents m q at hd
    simp [F.silent] at hd

/-- The two steps in either order, with their whole labels. -/
theorem exchange (running : p.ended = none) :
    ∃ r t, stepAt c env.unordered p b = some r ∧ stepAt c env.unordered q a = some t ∧
      (stepLabelOf p r b).Alike (stepLabelOf m q b) ∧ (stepLabelOf q t a).Alike (stepLabelOf m p a) ∧
      Machine.Alike r t := by
  have host : ∀ i, i < ((stepEvents m p).filter Event.host).length +
      ((stepEvents m q).filter Event.host).length → terminatesBy env (m.hostDone + i) = false := by
    intro i lt
    simp only [F.silent, List.filter_nil, List.length_nil, Nat.add_zero] at lt
    exact IndependentReads.hostOpen F.reach F.left F.live lt
  exact stepsExchangeDiamond C P c env m p q a b F.reach F.left F.right host (F.independent running)

theorem diamond (running : p.ended = none) :
    ∃ r t, stepAt c env.unordered p b = some r ∧ stepAt c env.unordered q a = some t ∧
      stepEvents p r = [] ∧ EventsAlike (stepEvents q t) (stepEvents m p) ∧ Machine.Alike r t := by
  obtain ⟨r, t, R, T, one, two, al⟩ := F.exchange running
  refine ⟨r, t, R, T, ?_, two.2.1, al⟩
  have h : EventsAlike (stepEvents p r) (stepEvents m q) := one.2.1
  simpa [F.silent] using h.1

end Fork
end Kernel.AccessComparison
