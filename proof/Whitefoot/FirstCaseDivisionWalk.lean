import Whitefoot.FirstCaseDivision
import Whitefoot.WalkSafe

/-!
# Every interleaving of the guarded division variant

`GuardedDivisionSafe` (`FirstCaseDivision.lean`) says that no execution of
the guarded variant, in any order of its inputs, has a stuck strand, that
each one that ends ends with status 0, and that from every machine one
reaches, one ends. The kernel evaluates the walk of every interleaving
(`Walk.lean`) of the variant from its start, under the empty environment
with every order open, testing at each machine that no strand's next step
reads the environment or is stuck, and at each machine where no strand has
a step that the execution ended with status 0; `walk_safe`
(`WalkSafe.lean`) carries what it finds to every environment. The started
context divides only once its guard holds, so the division is never stuck.
#1175's first measurement found every execution of the variant shorter than
29 steps; the walk's 40 bounds them.
-/

namespace Kernel

/-- The walk's test at each machine of the guarded variant: no strand's next
step reads the environment, and none is stuck. -/
def guardedDivisionNode (m : Machine SourcePt) : Bool :=
  envFree guardedDivisionCode m && noneStuck guardedDivisionCode ({} : Env).unordered m

/-- The walk's test where no strand has a step: the execution ended with
status 0. -/
def endsWithStatusZero (_ : Unit) (m : Machine SourcePt) : Bool :=
  m.ended == some (.owned (exitStatusValue 0))

/-- Every interleaving of the guarded variant under the empty environment
with every order open, evaluated by the kernel. -/
theorem guardedDivision_walk :
    walk guardedDivisionCode ({} : Env).unordered guardedDivisionNode (fun _ _ => ())
      endsWithStatusZero 40 () (Machine.start guardedDivisionCode) = true := by
  decide +kernel

theorem guardedDivisionNode_parts :
    ∀ m, guardedDivisionNode m = true →
      envFree guardedDivisionCode m = true ∧ noneStuck guardedDivisionCode ({} : Env).unordered m = true := by
  intro m h
  simpa only [guardedDivisionNode, Bool.and_eq_true] using h

theorem guardedDivisionSafe : GuardedDivisionSafe := by
  intro env m hr
  obtain ⟨hstuck, hleaf, hends⟩ := walk_safe guardedDivision_walk guardedDivisionNode_parts env
  refine ⟨hstuck m hr, fun hf => ?_, hends m hr⟩
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr
  simpa [endsWithStatusZero] using hleaf w m hp hf

end Kernel
