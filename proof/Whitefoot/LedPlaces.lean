import Whitefoot.StateCode

/-!
# The places steps of a type lead to

Where each root of a store has a type, `PlaceLed` says that steps of that type
(`TypeLeads`) lead from a root to a place. It asks nothing of the
words of a layout that find a slot, or of whether the length admits the element, so
a change of them leaves it. A word of a layout is no such place: `PlaceWord` is of
one to which a parameter that is only read may refer [TYPE-2].
-/

namespace Kernel

/-- The tag of the variant a store holds at a place. -/
def tagAt (s : Store) (p : Place) : Option Nat := (ownedAt s p).bind Owned.tag?

/-- The tags of the values at each path below a place of a store. -/
def tagsAt (s : Store) (b : Place) : Path → Option Nat := fun p => tagAt s (b.below p)

/-- Steps lead in the store from the root of the place `p`, which has the type `T`
gives it, to `p`, a part of the type `el`. -/
def PlaceLed (σ : StateSetting) (T : Root → Option σ.Ty) (s : Store) (p : Place) (el : σ.Ty) : Prop :=
  ∃ ty, T p.root = some ty ∧ TypeLeads σ (tagsAt s ⟨p.root, []⟩) ty p.path el

/-- The place `p` is a word of a value steps lead to: the one that holds a measure,
or another descriptor word a reference may name. -/
def PlaceWord (σ : StateSetting) (T : Root → Option σ.Ty) (s : Store) (p : Place) : Prop :=
  ∃ (d : Place) (el : σ.Ty) (w : Owned) (z : Path), PlaceLed σ T s d el ∧ ownedAt s d = some w ∧
    ((∃ m, σ.measurePath el w m = some z) ∨ σ.word el z = true) ∧ p = d.below z

end Kernel
