module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public meta import Whitefoot.WalkSplit
public meta import Whitefoot.FirstCaseDivision
public import Whitefoot.FirstCaseDivision
public import Whitefoot.WalkSafe
public import Whitefoot.WalkSplit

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
Its longest execution takes 36 steps; the walk's 40 bound it. The kernel
checks the walk's top and the rest in parts, one after another (`WalkSplit.lean`),
so that it holds one part's machines at once.
-/

@[expose] public section


set_option Elab.async false

namespace Kernel

/-- The walk's test where no source has a step: the execution ended with
status 0. -/
def endsWithStatusZero (_ : Unit) (m : Machine SourcePt) : Bool :=
  m.ended == some [(.owned (exitStatusValue 0))]

def divisionFrontier : List (List Nat) :=
  lit% pathsAt guardedDivisionCode ({} : Env).unordered 18 (Machine.start guardedDivisionCode)

def divisionPart : Nat → Bool :=
  walkPart guardedDivisionCode ({} : Env).unordered (checked guardedDivisionCode) (fun _ _ => ())
    endsWithStatusZero 22 () (Machine.start guardedDivisionCode) divisionFrontier 6

private theorem part0 : divisionPart 0 = true := by decide +kernel
private theorem part1 : divisionPart 1 = true := by decide +kernel
private theorem part2 : divisionPart 2 = true := by decide +kernel
private theorem part3 : divisionPart 3 = true := by decide +kernel
private theorem part4 : divisionPart 4 = true := by decide +kernel
private theorem part5 : divisionPart 5 = true := by decide +kernel

/-- Every interleaving of the guarded variant under the empty environment
with every order open, evaluated by the kernel. -/
theorem guardedDivision_walk :
    walk guardedDivisionCode ({} : Env).unordered (checked guardedDivisionCode) (fun _ _ => ())
      endsWithStatusZero 40 () (Machine.start guardedDivisionCode) = true :=
  walk_of_split_at (paths := divisionFrontier) (n := 22) (d := 18) (by decide +kernel)
    (walkAt_of_parts (n := 6) (by decide) fun
      | 0, _ => part0
      | 1, _ => part1
      | 2, _ => part2
      | 3, _ => part3
      | 4, _ => part4
      | 5, _ => part5
      | n + 6, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 6 n)))

theorem guardedDivisionSafe : GuardedDivisionSafe := by
  intro env m hr
  obtain ⟨hstuck, hfinal, _, hends⟩ := walk_safe guardedDivision_walk (fun _ h => h) env
  refine ⟨hstuck m hr, fun hf hb => ?_, hends m hr⟩
  obtain ⟨hr₀, hf₀⟩ := hfinal m hr hf hb
  obtain ⟨w, hp⟩ := reaches_iff_path.mp hr₀
  simpa [endsWithStatusZero] using walk_final guardedDivision_walk hp hf₀

end Kernel
