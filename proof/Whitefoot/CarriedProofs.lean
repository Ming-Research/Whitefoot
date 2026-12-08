import Whitefoot.CarriedStatements

/-!
# The proofs of part L11

Each theorem proves the statement of `CarriedStatements.lean` of its name,
with exactly that statement as its type, as `theorems.txt` lists it.
-/

namespace Kernel

namespace Carry

/-- A map after a `flatMap` is the `flatMap` of the maps. -/
theorem map_flatMap {α β γ : Type} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap fun a => (g a).map f
  | [] => rfl
  | a :: l => by
    show (g a ++ l.flatMap g).map f = (g a).map f ++ l.flatMap fun a => (g a).map f
    rw [List.map_append, map_flatMap f g l]

end Carry

/-- The steps `stepsOf` gives an L3 type have the types its Parts cell gives,
in order: a struct's fields and an enum's payload fields read at the type's
arguments, the element, the content `inner`, and a map's entry `Option<V>`. -/
theorem stepsOfAreOwnedParts : StepsOfAreOwnedParts := by
  intro inv t
  cases t
  case named d ts cs =>
    simp only [stepsOf, ownedStepTys]
    cases (rowOf inv (Ty.named d ts cs)).parts <;> simp only [partsStepTys, declFieldTys] <;>
      (try cases inv.declOf (Ty.named d ts cs)) <;>
      simp [Decl.allFields, Carry.map_flatMap, PartStep.ty, Function.comp_def]
  all_goals rfl

end Kernel
