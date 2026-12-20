import Whitefoot.ConcurrencyProof.MemberObjectPlaces

/-! # How a step changes an object's record and roots (#1599)

The shared statements are `ObjectRootSteps`, `AbsentRootsEmpty` and
`JoinChildrenFresh` in `ConcurrencyLemmas.lean`. The one-step law of
`MemberObjectPlaces.lean` (`StepLaw`, `Change`) gives how a step changes an
object's record and its frozen and word roots; this file adds from it that an
object with no record has empty roots at every machine a path reaches.
-/

namespace Kernel
namespace ObjectPlaces

variable {C P Q : Type} [Code C P] {c : C}

/-- An object's absent record and present root agree with a record's life. -/
theorem life_ne (m : Machine P) (o : ObjId) : life m o ≠ none ↔ m.obj? o ≠ none := by
  unfold life
  rcases h : m.obj? o with _ | ob <;> simp [h]

theorem life_none (m : Machine P) (o : ObjId) : life m o = none ↔ m.obj? o = none := by
  unfold life
  rcases h : m.obj? o with _ | ob <;> simp [h]

theorem dead_iff (m : Machine P) (o : ObjId) :
    (m.obj? o).all Obj.live = false ↔ life m o = some false := by
  unfold life
  rcases h : m.obj? o with _ | ob <;> simp [h]

/-- No object with no record has a frozen root or a word. -/
def RootsEmpty (m : Machine P) : Prop :=
  ∀ o : ObjId, life m o = none →
    m.store.root? (.frozen o) = none ∧ m.store.root? (.word o) = none

theorem emptyStart (c : C) : RootsEmpty (Machine.start c : Machine P) := by
  intro o _
  exact ⟨Machine.start_root?_none (fun x h => by cases h),
    Machine.start_root?_none (fun x h => by cases h)⟩

theorem validStep (law : StepLaw c) {env : Env} {m n : Machine P} {src : StepSource}
    {o : ObjId} {r : Root} (ok : Valid o r m) (step : stepAt c env m src = some n) :
    Valid o r n :=
  (stepSplit step).elim (fun h => (law ok h).valid) (fun q => (q ok).valid ok)

/-- A step keeps an object's root empty while the object has no record. -/
theorem emptyOne (law : StepLaw c) {env : Env} {m n : Machine P} {src : StepSource}
    {o : ObjId} {r : Root} (ok : Valid o r m) (e : life m o = none → m.store.root? r = none)
    (step : stepAt c env m src = some n) (hn : life n o = none) : n.store.root? r = none := by
  rcases stepSplit step with strand | quiet
  · have ch := law ok strand
    have absent : life m o = none := by
      by_contra h
      exact ch.stays h hn
    exact ch.empty absent (e absent) hn
  · have q := quiet ok
    rw [q.live] at hn
    rw [q.root]
    exact e hn

theorem emptyAlong (law : StepLaw c) {env : Env} {u v : Machine P} (path : Reaches c env u v)
    (ok : ∀ o r, Target o r → Valid o r u) (e : RootsEmpty u) : RootsEmpty v := by
  induction path with
  | refl => exact e
  | step m m' m'' src step _ ih =>
    refine ih (fun o r t => validStep law (ok o r t) step) ?_
    intro o hn
    exact ⟨emptyOne law (ok o (.frozen o) (Or.inl rfl)) (fun h => (e o h).1) step hn,
      emptyOne law (ok o (.word o) (Or.inr rfl)) (fun h => (e o h).2) step hn⟩

/-- At every machine an execution reaches, every object has a valid record of its roots'
facts and an object with no record has empty roots. -/
theorem reachedFacts (law : StepLaw c) {env : Env} {u : Machine P}
    (path : Reaches c env (Machine.start c) u) :
    RootsEmpty u ∧ ∀ o r, Target o r → Valid o r u :=
  ⟨emptyAlong law path (fun o r t => initial c t) (emptyStart c),
    fun o r t => (along law (initial c t) path).1⟩

end ObjectPlaces

section
open ObjectPlaces

/-- #1599. How one step can change an object's record, frozen root and word, and an
object's creation. -/
theorem objectRootSteps : ObjectRootSteps := by
  intro C P _ c env env' a m m' src o reached before step
  have law : StepLaw (P := P) c := stepLaw c
  obtain ⟨eA, okA⟩ := reachedFacts law reached
  have okM : ∀ o r, Target o r → Valid o r m := fun o r t => (along law (okA o r t) before).1
  have eM : RootsEmpty m := emptyAlong law before okA eA
  have ok1 := okM o (.frozen o) (Or.inl rfl)
  have ok2 := okM o (.word o) (Or.inr rfl)
  rcases stepSplit step with strand | quiet
  · have c1 := law ok1 strand
    have c2 := law ok2 strand
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => (life_ne m' o).mp (c1.stays ((life_ne m o).mpr h))
    · exact fun h => (dead_iff m' o).mpr (c1.dead ((dead_iff m o).mp h))
    · intro absent present
      have a1 := (life_none m o).mpr absent
      have a2 := (life_ne m' o).mpr present
      exact ⟨c1.born a1 a2, c1.made a1 a2⟩
    · intro diff
      by_cases hm : life m o = none
      · exact .inl ⟨(life_none m o).mp hm, fun h0 => diff
          ((eM o hm).1.trans (c1.empty hm (eM o hm).1 ((life_none m' o).mpr h0)).symm)⟩
      · right
        rcases c1.changed diff with ⟨absent, _⟩ | dead | ⟨rootEq, _⟩
        · exact (hm absent).elim
        · exact (dead_iff m' o).mpr dead
        · cases rootEq
    · intro diff
      by_cases hm : life m o = none
      · exact .inl ⟨(life_none m o).mp hm, fun h0 => diff
          ((eM o hm).2.trans (c2.empty hm (eM o hm).2 ((life_none m' o).mpr h0)).symm)⟩
      · by_cases hd : life m' o = some false
        · exact .inr (.inl ((dead_iff m' o).mpr hd))
        · obtain ⟨b, ⟨e, mem, kind⟩, root, k⟩ := c2.wrote rfl diff hm hd
          refine .inr (.inr ⟨e, mem, b, kind, ?_, root⟩)
          unfold Access.writes
          rw [k]
          decide
  · have q1 := quiet ok1
    have q2 := quiet ok2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => (life_ne m' o).mp (by rw [q1.live]; exact (life_ne m o).mpr h)
    · exact fun h => (dead_iff m' o).mpr (by rw [q1.live]; exact (dead_iff m o).mp h)
    · intro absent present
      exact ((life_ne m' o).mpr present
        (q1.live.trans ((life_none m o).mpr absent))).elim
    · exact fun diff => (diff q1.root.symm).elim
    · exact fun diff => (diff q2.root.symm).elim

/-- #1599. An object with no record has an empty frozen root and an empty word. -/
theorem absentRootsEmpty : AbsentRootsEmpty := by
  intro C P Q _ c env J V den T m facts o
  have law : StepLaw (P := P) c := stepLaw c
  refine ⟨fun u hu hn => ?_, fun y k start hs u path hn => ?_⟩
  · obtain ⟨hu1, _⟩ := hu
    exact (reachedFacts law hu1).1 o ((life_none u o).mpr hn)
  · obtain ⟨before, s, reach, step, _⟩ := hs
    have toStart : Reaches c env (Machine.start c) start :=
      appendPath reach (.step _ _ _ (.strand s) step (.refl _))
    obtain ⟨eS, okS⟩ := reachedFacts law toStart
    exact (emptyAlong law (StepsAlone.reaches path) okS eS) o ((life_none u o).mpr hn)

end
end Kernel
