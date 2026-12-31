module

public import Whitefoot.ConcurrencyProof.ChildObjectEvents
public import Whitefoot.ConcurrencyProof.HandleOrder

/-! # Object cleanup on a recorded trace prefix -/

@[expose] public section


namespace Kernel.ChildEvents

variable {C P : Type} [Code C P] {c : C} {env : Env} {u v : Machine P} {i : Nat}

/-- An end already in the trace fixes both the object's death and
its kind. Later changes to the object table cannot create this flag. -/
private theorem flag_before {src : StepSource} (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some v) (lt : i < u.trace.size)
    (flag : v.objectReleaseAt i = true) : u.objectReleaseAt i = true := by
  obtain ⟨s, p, origin, o, ev, clean, prior⟩ := objectReleaseAt_cases flag
  obtain ⟨_, tr⟩ := (FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step).trace
  rw [← Array.getElem?_toList, ← tr, List.getElem?_append_left (by simpa using lt),
    Array.getElem?_toList] at ev
  rw [← tr, List.take_append_of_le_length (by simpa using Nat.le_of_lt lt)] at prior
  refine objectReleaseAt_of ev ?_ prior
  obtain ⟨j, seen⟩ := List.mem_iff_getElem?.mp
    (List.mem_of_mem_take (List.mem_reverse.mp (List.mem_of_find?_eq_some prior)))
  rw [Array.getElem?_toList] at seen
  obtain ⟨a, old⟩ := Option.ne_none_iff_exists'.mp (HandleOrder.life_old reach seen rfl)
  have dead : a.live = false := Bool.eq_false_iff.mpr fun h =>
    HandleOrder.no_end reach (o := o) (by simp [Machine.liveAt, old, h]) seen rfl
  have inv := OtherStep.Inv.path reach (OtherStep.Inv.start c)
  have h := cleanup_clean clean
  obtain ⟨k, hc, roots⟩ := clean_cleanup h
  rw [clean] at hc
  have ko := Option.some.inj hc
  subst k
  obtain ⟨l, b, found, _, _, rfl⟩ := h
  have same : l = o := root_obj_eq (r := b.kind.root l) (by cases b.kind <;> simp [ObjKind.root]) roots
  subst l
  have life := (OtherStep.Inv.step inv step).life o
  rw [old, found] at life
  have zero := inv.dead o a old dead
  rw [life.1]
  cases kind : a.kind <;> simp [Machine.cleanupObject?, ObjKind.root, old, dead, zero, kind]

/-- Classification of a recorded event is independent of the suffix,
including steps after a race. -/
theorem releaseAt_reaches (reach : Reaches c env (Machine.start c) u)
    (later : Reaches c env u v) (lt : i < u.trace.size) :
    u.objectReleaseAt i = v.objectReleaseAt i := by
  induction later with
  | refl => rfl
  | step x y z src step _ ih =>
    have fi := FrameStep.inv_reaches reach (FrameStep.inv_start c)
    have le := (FrameStep.stepAt_rel fi step).trace.length_le
    simp only [Array.length_toList] at le
    rw [← ih (reach.tail step) (Nat.lt_of_lt_of_le lt le)]
    exact Bool.eq_iff_iff.mpr ⟨flag_step (OtherStep.Inv.path reach (OtherStep.Inv.start c)) fi step,
      flag_before reach step lt⟩

end Kernel.ChildEvents
