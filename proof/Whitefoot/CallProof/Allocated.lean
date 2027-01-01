module

public import Whitefoot.CallProof.Standing

/-! # What had a number before an activation began [PAR-1] -/

@[expose] public section


namespace Kernel
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

namespace CallProof

variable {T K C P : Type}

section
variable [Code C P] {c : C} {env : Env} {m : Machine P} {ms : Nat → Machine P} {p : Nat} {act : ActId}

theorem head_framed {st : Strand P} {f : Frame P} {rest : List (Frame P)} (frames : st.frames = f :: rest) :
    f.act ∈ framed st :=
  mem_framed.mpr ⟨f, by rw [frames]; exact List.mem_cons_self, rfl⟩

theorem running_allocated {s : StrandId} {st : Strand P} {f : Frame P} (run : RunningFrame c env m s st f) :
    FrameStep.Allocated m f.act := by
  obtain ⟨reach, _, look, _, _, rest, frames⟩ := run
  exact frame_allocated reach (List.mem_of_find?_eq_some look) (head_framed frames)

theorem running_mem {s : StrandId} {st : Strand P} {fr : Frame P} (run : RunningFrame c env m s st fr) :
    st ∈ m.strands ∧ fr ∈ st.frames := by
  obtain ⟨_, _, look, _, _, rest, frames⟩ := run
  exact ⟨List.mem_of_find?_eq_some look, by rw [frames]; exact List.mem_cons_self⟩

theorem running_has {s : StrandId} {st : Strand P} {f : Frame P} (run : RunningFrame c env m s st f) :
    m.hasFrame f.act := by
  obtain ⟨_, _, look, _, _, rest, frames⟩ := run
  exact ⟨st, List.mem_of_find?_eq_some look, f, by rw [frames]; exact List.mem_cons_self, rfl⟩

/-- The activation a chain of beginnings starts at had a number where the one
it ends in had. -/
theorem begun_allocated (run : RunTo c env ms p) {a b : ActId} (h : BegunFrom c env ms p a b)
    (al : FrameStep.Allocated (ms p) b) : FrameStep.Allocated (ms p) a := by
  induction h with
  | self => exact al
  | step _ begins lt ih =>
    exact ih (allocated_along begins.running.1 (run.reaches (Nat.le_of_lt lt) (Nat.le_refl _))
      (running_allocated begins.running))

/-- A chain that ends in an activation with a number at an earlier turn was
there then. -/
theorem begun_at (run : RunTo c env ms p) {t : Nat} (le : t ≤ p) {a b : ActId} (h : BegunFrom c env ms p a b)
    (al : FrameStep.Allocated (ms t) b) : BegunFrom c env ms t a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact h
  | succ k ih =>
    have less : t ≤ t + k := Nat.le_add_right _ _
    exact ih (run.before (Nat.le_succ _)) less (begun_back run h
      (allocated_along (run.started (Nat.le_succ_of_le less)) (run.reaches less (Nat.le_succ _)) al))

/-- Nothing begun from an activation had a number before the step that began
it. -/
theorem begun_after (run : RunTo c env ms p) {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {b : ActId}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p) (h : BegunFrom c env ms p act b) :
    ¬ FrameStep.Allocated (ms j) b := fun al =>
  (begun_fresh begins).1 (begun_allocated (run.before (Nat.le_of_lt lt)) (begun_at run (Nat.le_of_lt lt) h al) al)

theorem begun_later (run : RunTo c env ms p) {j t : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {b : ActId}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p) (h : BegunFrom c env ms p act b)
    (le : t ≤ p) (al : FrameStep.Allocated (ms t) b) : j < t := by
  refine Nat.lt_of_not_le fun back => begun_after run begins lt h ?_
  exact allocated_along (run.started le) (run.reaches back (Nat.le_of_lt lt)) al

theorem start_allocated (run : RunTo c env ms p) {j : Nat} (le : j ≤ p) :
    FrameStep.Allocated (ms j) (startFrame (P := P) c).act := by
  refine allocated_along (.refl _) (run.started le) (frame_allocated (env := env) (.refl _) ?_
    (y := { id := [], frames := [{ point := Code.entry c, act := (Code.entryStart (P := P) c).act, origin := [] }] }) ?_)
  · exact List.mem_singleton.mpr rfl
  · exact List.mem_cons_self

/-- An activation a step began is not the execution's first. -/
theorem begun_not_first (run : RunTo c env ms p) {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId}
    (begins : BeginsAt c env (ms j) s st g (ms (j + 1)) act) (lt : j < p) : act ≠ (startFrame (P := P) c).act := by
  rintro rfl
  exact (begun_fresh begins).1 (start_allocated run (Nat.le_of_lt lt))

end

section
variable {prog : Prog T K} {r : Realization T P}

theorem _root_.Kernel.AtNode.same {pt : P} {gn gn' : String} {k k' : Nat} {g g' : Fn T K} {b b' : BodyView T}
    (h : AtNode prog r pt gn k g b) (h' : AtNode prog r pt gn' k' g' b') : gn = gn' ∧ k = k' ∧ g = g' ∧ b = b' := by
  obtain ⟨site, fn, body⟩ := h
  obtain ⟨site', fn', body'⟩ := h'
  cases Option.some.inj (site.symm.trans site')
  cases Option.some.inj (fn.symm.trans fn')
  exact ⟨rfl, rfl, rfl, Option.some.inj (body.symm.trans body')⟩

end

end CallProof
end Kernel
