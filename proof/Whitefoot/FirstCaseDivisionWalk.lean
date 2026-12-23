import Whitefoot.FirstCaseDivision
import Whitefoot.WalkSafe

/-!
# Every interleaving of the guarded division variant

`GuardedDivisionSafe` (`FirstCaseDivision.lean`) says that no execution of
the guarded variant, in any order of its inputs, has a stuck strand, that
each one that ends ends with status 0, and that from every machine one
reaches, one ends, the host's termination aside. The kernel evaluates the
walk of every interleaving (`Walk.lean`) of the variant from its start,
under the empty environment with every order open, testing at each machine
that no strand's next step reads the environment, is stuck or takes more
than one host effect, and that the host has not ended the execution
(`checked`), and at each machine where no source has a step that the
execution ended with status 0; `walk_safe` (`WalkSafe.lean`) carries what it
finds to every environment, where the host may also terminate the
execution. The started
context divides only once its guard holds, so the division is never stuck.
#1175's first measurement found every execution of the variant shorter than
29 steps; the walk's 40 bounds them.
-/

namespace Kernel

/-- The walk's test where no source has a step: the execution ended with
status 0. -/
def endsWithStatusZero (_ : Unit) (m : Machine SourcePt) : Bool :=
  m.ended == some (.owned (exitStatusValue 0))

/-- Every interleaving of the guarded variant under the empty environment
with every order open, evaluated by the kernel. -/
theorem guardedDivision_walk :
    walk guardedDivisionCode ({} : Env).unordered (checked guardedDivisionCode) (fun _ _ => ())
      endsWithStatusZero 40 () (Machine.start guardedDivisionCode) = true := by
  decide +kernel

theorem guardedDivisionSafe : GuardedDivisionSafe := by
  intro env m hr
  obtain ⟨hstuck, hfinal, _, hends⟩ := walk_safe guardedDivision_walk (fun _ h => h) env
  refine ⟨hstuck m hr, fun hf hb => ?_, hends m hr⟩
  obtain ⟨hr₀, hf₀⟩ := hfinal m hr hf hb
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr₀
  simpa [endsWithStatusZero] using walk_final guardedDivision_walk hp hf₀

end Kernel
