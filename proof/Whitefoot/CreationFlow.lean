module

public import Whitefoot.Prelude.LinkedPoints

/-! # The two controls of a supplied object constructor

The name at a continuation also names the entry. Track the exact points
and constrain every successful execution of each row, including executions
with other stores or redirections.
-/

@[expose] public section


namespace Kernel
open Prelude

variable {C P : Type} [Code C P]

structure CreationFlow (c : C) (entry next : P) (kind : ObjKind) (walk : Owned → List ObjId) : Prop where
  distinct : entry ≠ next
  first : ∀ a reach store out events ctl, execRow reach (Code.rowAt c entry a) store [] =
    .ok out events ctl → ∃ value, ctl = .create kind walk value (resultPlace a) next
  after : ∀ a reach store out events ctl, execRow reach (Code.rowAt c next a) store [] =
    .ok out events ctl → ∃ value, ctl = .ret [value]

/-- The same row equations work for linked points and for the two phases
of a source point when the reader installs these definitions. -/
theorem CreationFlow.of_rows {c : C} {entry next : P} {kind : ObjKind} {walk : Owned → List ObjId}
    {tc : TypeCells Ty} {param : BoundaryParam Ty} (different : entry ≠ next)
    (first : ∀ a, Code.rowAt c entry a = takeArg tc a param fun h =>
      (ObjectOp.create kind walk).apply h (resultPlace a) next)
    (after : ∀ a, Code.rowAt c next a = takeResult a) :
    CreationFlow c entry next kind walk := by
  refine ⟨different, ?_, ?_⟩
  · intro a reach store out events ctl ran
    rw [first] at ran
    have arg : ∃ h u es, execRow reach ((ObjectOp.create kind walk).apply h (resultPlace a) next) u es =
        .ok out events ctl := by
      unfold takeArg at ran
      dsimp only at ran
      split at ran <;> rw [execRow] at ran <;> dsimp only at ran <;> split at ran
      all_goals first | exact ⟨_, _, _, ran⟩ | cases ran
    obtain ⟨h, u, es, done⟩ := arg
    cases h <;> simp only [ObjectOp.apply, execRow] at done <;> cases done
    exact ⟨_, rfl⟩
  · intro a reach store out events ctl ran
    rw [after, takeResult, execRow] at ran
    dsimp only at ran
    split at ran
    · split at ran <;> simp only [ret, execRow] at ran <;> cases ran
      exact ⟨_, rfl⟩
    · cases ran

/-- Use the actual two projected rows. Equality after decoding the phase
alone would also admit a noncanonical phase. -/
theorem CreationFlow.at_source {D : Type} [Code D SourcePt] {code : D} {i : Nat}
    {tc : TypeCells Ty} {param : BoundaryParam Ty} {kind : ObjKind} {walk : Owned → List ObjId}
    (first : ∀ a, Code.rowAt code (suppliedPt i) a = takeArg tc a param fun h =>
      (ObjectOp.create kind walk).apply h (resultPlace a) (LinkedPoints.pointOf (.resume i)))
    (after : ∀ a, Code.rowAt code (LinkedPoints.pointOf (.resume i)) a = takeResult a) :
    CreationFlow code (LinkedPoints.pointOf (.enter i)) (LinkedPoints.pointOf (.resume i)) kind walk :=
  CreationFlow.of_rows (by
    intro eq
    have bad : (0 : Nat) = 1 := congrArg SourcePt.phase eq
    cases bad) first after

end Kernel
