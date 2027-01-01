module

public import Whitefoot.ConcurrencyProof.CommutingSteps
public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.ContextParts

/-! # A ready step beside a silent step

A step is silent where it makes no event but window records: what is left of
its events once they are left out (`unrecorded`) is empty. A window record is
no access, names no root and no object, and orders nothing, but independent
steps in either order need not make equal ones (`Fixtures/WindowOrder.lean`). -/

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
  silent : unrecorded (stepEvents m q) = []

/-- Where only window records are left out of a list and nothing remains,
each of its events is one. -/
theorem silent_kind {l : List Event} (quiet : unrecorded l = []) {e : Event} (he : e ∈ l) :
    ∃ b, e.kind = .window b := by
  cases h : e.kind with
  | window b => exact ⟨b, rfl⟩
  | _ =>
    have mem := clear_mem he (by rw [h]; rfl)
    rw [quiet] at mem
    cases mem

theorem silent_running (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m b = some q) (quiet : unrecorded (stepEvents m q) = []) : q.ended = none := by
  apply Classical.byContradiction
  intro ended
  obtain ⟨e, he, last⟩ := StepKeeps.endingEvent reach step (StepSquare.going step) ended
  obtain ⟨b, kind⟩ := silent_kind quiet he
  simp [Event.ending, kind] at last

omit [Code C P] in
private theorem silent_host (quiet : unrecorded (stepEvents m q) = []) :
    (stepEvents m q).filter Event.host = [] := by
  refine List.filter_eq_nil_iff.mpr fun e he => ?_
  obtain ⟨b, kind⟩ := silent_kind quiet he
  simp [Event.host, kind]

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

theorem beside : IndependentReads.Beside c env.unordered a b m q m p q ∧
    ∀ e ∈ stepEvents m p, e.kind ≠ .start b.concerns := by
  have rows := F.inputs.rows m p a F.reach F.free F.left
  obtain ⟨x, X, active⟩ := stepping F.reach F.left F.live rows
  obtain ⟨y, Y, active'⟩ := stepping F.reach F.right F.liveRight
    (F.inputs.rows m q b F.reach F.free F.right)
  have ne := CommutingSteps.concerned F.reach F.left F.right F.live F.liveRight F.different
  have T : Two c env.unordered m a.concerns b.concerns x y :=
    ⟨F.reach, MemberRestriction.localRows (.step _ _ _ _ F.left (.refl _)) rows, ne,
      MemberBeside.separatedTogether F.reach F.left F.live F.right F.liveRight ne,
      X.look, Y.look, active, active'⟩
  have names : ∀ e ∈ stepEvents m p, ∀ act ∈ m.stepActs q b.concerns, ∀ name,
      ¬ e.names (.binding act name) :=
    fun _ he _ h _ => X.foreign T.symm F.inputs.values he (Y.compared h)
  refine ⟨⟨F.reach, F.right, .inl ⟨rfl, rfl⟩, F.left, F.live, ne, ?_, ?_,
    ⟨?_, ?_⟩, ?_, names, ?_⟩, fun _ he kind => X.starts he kind ⟨y, Y.look⟩⟩
  · intro e _ d hd x y _ kind
    obtain ⟨b, window⟩ := silent_kind F.silent hd
    cases window.symm.trans kind
  · intro e _ d hd o v v' _ use
    obtain ⟨b, window⟩ := silent_kind F.silent hd
    rw [window] at use
    cases use
  · intro g guard z hz act mem name root
    obtain ⟨_, _, point, _⟩ := StepsPass.guardPoint F.inputs.guards F.reach F.left guard
    obtain ⟨e, he, kind⟩ := point.read hz
    exact names e he act mem name (StepsPass.names_access kind root)
  · intro e he
    change e ∈ stepEvents m q at he
    obtain ⟨b, window⟩ := silent_kind F.silent he
    refine ⟨by simp [window], by simp [window], by simp [Event.ending, window], fun g _ => ?_, fun _ _ _ names => ?_,
      fun _ _ _ _ _ _ names => ?_⟩
    · exact ⟨fun _ _ => ⟨by simp [window], by simp [window]⟩, fun a kind => by cases window.symm.trans kind⟩
    · simp [Event.names, window] at names
    · simp [Event.rebinds, window] at names
  · intro e he kind
    obtain ⟨z, look, done⟩ := X.ends he kind
    obtain rfl := Option.some.inj (Y.look.symm.trans look)
    exact Bool.false_ne_true (active'.symm.trans done)
  · intro e _ d hd x y w _ kind
    obtain ⟨b, window⟩ := silent_kind F.silent hd
    cases window.symm.trans kind

/-- Replaying the left step needs no step after its result. -/
theorem replay : ∃ r, StepSquare.Side SameStrand c env a m p q r := by
  apply StepSquare.side frameRepeats F.reach (F.reach.tail F.right) F.left
  apply IndependentReads.independentReads F.beside.1
  · intro e _ d hd o v v' _ use
    obtain ⟨b, window⟩ := silent_kind F.silent hd
    rw [window] at use
    cases use
  · have host := (stepCountsFromEvents C P c env.unordered m q b F.reach F.right).2.1
    rw [List.countP_eq_length_filter, silent_host F.silent] at host
    simp [host]

theorem independent (running : p.ended = none) :
    (stepLabelOf m p a).Independent (stepLabelOf m q b) := by
  obtain ⟨H, starts⟩ := F.beside
  have plain : ∀ g, (stepLabelOf m q b).guard ≠ some g := by
    intro g guard
    obtain ⟨_, _, point, _⟩ := StepsPass.guardPoint F.inputs.guards F.reach F.right guard
    obtain ⟨e, he, kind⟩ := point.effect
    obtain ⟨b, window⟩ := silent_kind F.silent he
    cases window.symm.trans kind
  refine ⟨H.ne, H.apart, ?_, H.spares, ⟨fun g h => (plain g h).elim, ?_⟩, H.words⟩
  · intro e _ d hd o v v' _ use
    change d ∈ stepEvents m q at hd
    obtain ⟨b, window⟩ := silent_kind F.silent hd
    rw [window] at use
    cases use
  · intro e he
    refine ⟨starts e he, H.joinsNot e he, ReorderEvents.runningEvents F.reach F.left F.live running e he,
      fun g h => (plain g h).elim, H.names e he, ?_⟩
    intro d hd rs kind
    change d ∈ stepEvents m q at hd
    obtain ⟨b, window⟩ := silent_kind F.silent hd
    cases window.symm.trans kind

theorem diamond (running : p.ended = none) :
    ∃ r t, stepAt c env.unordered p b = some r ∧ stepAt c env.unordered q a = some t ∧
      unrecorded (stepEvents p r) = [] ∧ EventsAlike (stepEvents q t) (stepEvents m p) ∧ Machine.Alike r t := by
  have host : ∀ i, i < ((stepEvents m p).filter Event.host).length +
      ((stepEvents m q).filter Event.host).length → terminatesBy env (m.hostDone + i) = false := by
    intro i lt
    simp only [silent_host F.silent, List.length_nil, Nat.add_zero] at lt
    exact IndependentReads.hostOpen F.reach F.left F.live lt
  obtain ⟨r, t, R, T, one, two, al⟩ := stepsExchangeDiamond C P c env m p q a b
    F.reach F.left F.right host (F.independent running)
  refine ⟨r, t, R, T, ?_, two.2.1, al⟩
  have h : EventsAlike (stepEvents p r) (stepEvents m q) := one.2.1
  simpa [F.silent] using h.1

end Fork
end Kernel.AccessComparison
