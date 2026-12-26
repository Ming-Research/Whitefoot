import Whitefoot.Interfaces
import Whitefoot.State

/-!
# A path of chapter 9 from what a parameter holds

A state reads a store part by part, and chapter 9 names places by paths. These say of
one path what both ask of the store: that each step meets its bounds and its shape
(`StandsFrom`), that the values it takes payloads of hold their variants
(`VariantsHeld`), and that the windows it counts slots in fit their types
(`FitsAlong`).
-/

namespace Kernel

variable {T : Type}

/-- The selection the steps lead to, from another. -/
def walkFrom (tc : TypeCells T) (val : Valuation) (st : Store) (x : Option Sel) (steps : List (StepR T)) :
    Option Sel :=
  steps.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) x

/-- Whether the value at a selection holds the variant a payload step is taken
of, as chapter 7 asks of a place an access names (`Query.variant`). -/
def tagHeld (st : Store) : Sel → StepR T → Prop
  | .one p, .payload v _ => ∃ a, ownedAt st p = some a ∧ a.tag? = some v
  | _, _ => True

/-- Each payload step of a walk is taken of a value that holds its variant. -/
def VariantsHeld (tc : TypeCells T) (val : Valuation) (st : Store) : Sel → List (StepR T) → Prop
  | _, [] => True
  | x, s :: steps => tagHeld st x s ∧ ∀ y, selStep tc val st x s = some y → VariantsHeld tc val st y steps

/-- Each value a step of the path counts slots in fits the step's type, as far as
the values hold the variants the path is taken of. -/
def FitsAlong (tc : TypeCells T) (val : Valuation) (st : Store) (Fit : T → Owned → Prop) :
    Sel → List (StepR T) → Prop
  | _, [] => True
  | x, s :: ss => (∀ q b a, x = .one q → s.baseTy? = some b → ownedAt st q = some a → Fit b a) ∧
      (tagHeld st x s → ∀ y, selStep tc val st x s = some y → FitsAlong tc val st Fit y ss)

/-- The steps lead from `x` to `y`, each within its bounds and shape. -/
def StandsFrom [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (x : Sel) (ts : List (StepR T))
    (y : Sel) : Prop :=
  stepsHeld tc val st x ts = true ∧ walkFrom tc val st (some x) ts = some y

end Kernel
