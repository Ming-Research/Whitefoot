import Whitefoot.ReadProgram.StateInputs
import Whitefoot.CallPlaces

/-! # Complete paths of the declared row (EFF-1) -/

namespace Kernel.ReadProgram

private theorem plain_declared {xs : List RStep} {p : SPath} (h : plainSteps xs = some p) :
    xs.map declaredStep = (p.map Sum.inl : List DeclaredStep).map some := by
  induction xs generalizing p with
  | nil => cases h; rfl
  | cons a xs ih =>
    unfold plainSteps at h
    rw [List.mapM_cons] at h
    cases a <;> simp only [bind, Option.bind, pure, Option.pure] at h
    all_goals try contradiction
    all_goals
      cases tail : plainSteps xs with
      | none => unfold plainSteps at tail; rw [tail] at h; contradiction
      | some ys =>
        have eq := ih tail
        unfold plainSteps at tail
        rw [tail] at h
        cases h
        exact congrArg (List.cons _) eq

/-- A successful reading preserves every step, including a segment subscript.
A suffix after a selection has to be a plain path in this representation. -/
theorem regionOf_written {inv : Inventory} {t : Ty} {xs : List RStep} {r : RowRegion}
    (h : regionOf inv t xs = some r) : writtenAs r xs = true := by
  apply decide_eq_true
  induction xs generalizing t r with
  | nil => cases h; rfl
  | cons a xs ih =>
    cases a <;> simp only [regionOf] at h
    case below => contradiction
    case measure m =>
      cases xs with
      | nil => cases h; rfl
      | cons => contradiction
    all_goals try split at h
    all_goals
      first
      | obtain ⟨u, _, found⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp found
        exact congrArg (List.cons _) (ih hd)
      | obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
        exact congrArg (List.cons _) (plain_declared hp)

theorem regionOf_code {inv : Inventory} {t : Ty} {xs : List RStep} {r : RowRegion}
    (h : regionOf inv t xs = some r) : r.code = some xs :=
  CallPlaces.code_of_written (regionOf_written h)

end Kernel.ReadProgram
