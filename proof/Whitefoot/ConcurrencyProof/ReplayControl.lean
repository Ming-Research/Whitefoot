import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.ConcurrencyProof.MemberLineage
import Whitefoot.OwnProofs.Strands

/-! # One step of the child as a segment of the starter's (#1168)

The shared statement is `MemberReplayControl` in `ConcurrencyLemmas.lean`.
A strand run alone with all orders open is not stopped by an order, by
exhaustion or by the host's termination, so each of its steps is the strand
step itself. The starter runs alone from its own launch, so the member
obligations give each of its rows there.
-/

namespace Kernel
namespace ReplayControl

variable {C P Q : Type}

/-! ## Steps alone with all orders open -/

theorem soloTurn (env : Env) (m : Machine P) (s : StrandId) (eff : List Effect) :
    stepInTurn env.solo m s eff = true := by
  apply List.all_eq_true.mpr
  intro i hi
  rw [List.getElem?_eq_getElem (List.mem_range.mp hi)]
  cases eff[i]'(List.mem_range.mp hi) <;>
    simp [inTurn, Env.solo, Env.unordered, namesNext, terminatesBy] <;> split <;> rfl

theorem soloRoom (env : Env) (m : Machine P) : m.exhausted env.solo = false := by
  simp [Machine.exhausted, Env.solo, Env.unordered, Exhaust.never]

/-- A step alone is the strand's step, committed. -/
theorem soloStepBy [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId}
    (h : stepBy c env.solo m s = some n) :
    ∃ n' e, stepStrand c env.solo m s = .next n' e ∧ n = commit n' e := by
  obtain ⟨n', e, hs⟩ := stepBy_next h
  refine ⟨n', e, hs, ?_⟩
  simp only [stepBy, hs, soloTurn, ↓reduceIte, Option.some.injEq] at h
  exact h.symm

/-- A strand that takes a step has not completed. -/
theorem active_of_step [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId}
    {t : Strand P} (h : stepBy c env m s = some n) (found : m.strand? s = some t) :
    t.completed = false := by
  obtain ⟨n', e, hs⟩ := stepBy_next h
  obtain ⟨_, ⟨t', found', active⟩, _⟩ := stepStrand_next_shape hs
  obtain rfl : t = t' := Option.some.inj (found.symm.trans found')
  exact active

/-- The rest of a run to a machine at which the strand has completed
begins with the strand's next step. -/
theorem remaining_next [Code C P] {c : C} {env : Env} {s : StrandId} {u u' v : Machine P}
    (path : StepsAlone c env s (fun _ => True) u v) (step : stepBy c env u s = some u')
    (complete : ∃ x, v.strand? s = some x ∧ x.completed = true) :
    StepsAlone c env s (fun _ => True) u' v := by
  cases path with
  | refl =>
    obtain ⟨x, found, done⟩ := complete
    have active := active_of_step step found
    rw [done] at active
    cases active
  | step _ m' _ _ first rest =>
    obtain rfl : m' = u' := Option.some.inj (first.symm.trans step)
    exact rest

theorem snoc [Code C P] {c : C} {env : Env} {s : StrandId} {inside : Machine P → Prop}
    {a m n : Machine P} (path : StepsAlone c env s inside a m) (here : inside m)
    (step : stepBy c env m s = some n) : StepsAlone c env s inside a n :=
  path.trans (.step _ _ _ here step (.refl _))

theorem weaken [Code C P] {c : C} {env : Env} {s : StrandId} {inside : Machine P → Prop}
    {a m : Machine P} (path : StepsAlone c env s inside a m) :
    StepsAlone c env s (fun _ => True) a m := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ _ move _ ih => exact .step _ _ _ trivial move ih

theorem reachesAppend [Code C P] {c : C} {env : Env} {a m n : Machine P}
    (first : Reaches c env a m) (second : Reaches c env m n) : Reaches c env a n := by
  induction first with
  | refl => exact second
  | step _ _ _ src move _ ih => exact .step _ _ _ src move (ih second)

/-! ## The starter's own run -/

section
variable [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {m : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
  {b : MemberSite P} {ids : List StrandId} {n start after : Machine P} {z : StrandId}
  {varied : Store} {v q : Machine P} {current : Strand P} {rest : List (Frame P)}

/-- The starter's launch, as a launch before `m`, and its proved
obligations. -/
theorem starterBirth
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest) :
    MemberStart c env m y k start ∧ J.obligations ((V k.origin k.site).member k.index) = .proved := by
  obtain ⟨before, s, reached, step, suffix, absent, mem, taken⟩ := given.paused.birth
  obtain ⟨_, _, _, _, _, _, _, launchStep, later⟩ := given.ready.wait.launch
  have birth : MemberStart c env m y k start :=
    ⟨before, s, reached, step,
      reachesAppend suffix (.step _ _ _ (.strand b.starter.id) launchStep later),
      absent, mem, taken⟩
  refine ⟨birth, ?_⟩
  have history := memberLineage C P Q c env J V den T m given.facts y k st start given.ready.member
    given.ready.taken given.ready.live given.ready.wait.current given.ready.running birth
  obtain ⟨b', occurs, _, origin, site, _, index, _⟩ := history.launch
  have free := MemberSite.unbarred occurs given.facts.faithful.sites given.facts.permitted index
  simp [Member.barred] at free
  rw [site, origin]
  exact free.2

/-- The starter's run alone from its launch to a machine of its path from
`q`. -/
theorem starterPath
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {w : Machine P} {inside : Machine P → Prop} (path : StepsAlone c env.solo b.starter.id inside q w) :
    StepsAlone c env.solo y (fun _ => True) start w := by
  have id : b.starter.id = y := given.paused.id
  rw [id] at path
  have first : StepsAlone c env.solo y (fun _ => True) n after := .step _ _ _ trivial given.first (.refl _)
  have earlier := given.input.earlier
  rw [id] at earlier
  exact (given.paused.alone.trans first).trans ((weaken earlier).trans (weaken path))

/-- At each machine of the starter's run from `q`, its rows are defined and
non-waiting. -/
theorem starterRows
    (given : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {w : Machine P} {inside : Machine P → Prop} (path : StepsAlone c env.solo b.starter.id inside q w) :
    (∀ why, stepStrand c env.solo w y ≠ .stop (.stuck why)) ∧ SoloRow c env w y ∧ CopyNamesApart c w y := by
  obtain ⟨birth, proved⟩ := starterBirth given
  have sound := given.facts.obligations y k start birth proved w (starterPath given path)
  exact ⟨sound.1, sound.2.1, sound.2.2.1⟩

end

end ReplayControl
end Kernel
