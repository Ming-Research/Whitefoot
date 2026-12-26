import Whitefoot.StateCode

/-!
# The places steps of a type lead to

A program names a part of a value by steps of the value's type: a field, a field
of the variant it holds, an element. Where each root of a store has a type,
`PlaceLed` says that such steps lead from a root to a place. It asks nothing of the
words of a layout that find a slot, or of whether the length admits the element, so
a change of them leaves it. A word of a layout is no such place: `PlaceWord` is of
the one that holds a measure, to which a parameter that is only read may refer
[TYPE-2].
-/

namespace Kernel

/-- One step of the type `ty` reaches the part `t`, of the type `el`, of a value
with the tag `tag`. -/
inductive TypeStep (σ : StateSetting) (tag : Option Nat) (ty : σ.Ty) : Path → σ.Ty → Prop
  | field (f : String) (i : Nat) (el : σ.Ty) : σ.field ty f = some (i, el) → TypeStep σ tag ty [i] el
  | payload (vn f : String) (vs : List String) (i : Nat) (el : σ.Ty) : σ.variants ty = some vs →
      σ.payloadField ty vn f = some (i, el) → tag.isSome = true → indexIn vn vs = tag → TypeStep σ tag ty [i] el
  | slot (k : Nat) (el : σ.Ty) : σ.element ty = some el → TypeStep σ tag ty (σ.toRelSetting.slotPath ty k) el

/-- Steps of the type `ty` lead to the path `q`, which has the type `el`, in a
value whose parts have the tags `tags`. -/
inductive TypeLeads (σ : StateSetting) : (Path → Option Nat) → σ.Ty → Path → σ.Ty → Prop
  | nil (tags : Path → Option Nat) (ty : σ.Ty) : TypeLeads σ tags ty [] ty
  | cons {tags : Path → Option Nat} {ty : σ.Ty} (t q : Path) (mid el : σ.Ty) : TypeStep σ (tags []) ty t mid →
      TypeLeads σ (fun r => tags (t ++ r)) mid q el → TypeLeads σ tags ty (t ++ q) el

/-- The tag of the variant a store holds at a place. -/
def tagAt (s : Store) (p : Place) : Option Nat := (ownedAt s p).bind Owned.tag?

/-- The tags of the values at each path below a place of a store. -/
def tagsAt (s : Store) (b : Place) : Path → Option Nat := fun p => tagAt s (b.below p)

/-- Steps lead in the store from the root of the place `p`, which has the type `T`
gives it, to `p`, a part of the type `el`. -/
def PlaceLed (σ : StateSetting) (T : Root → Option σ.Ty) (s : Store) (p : Place) (el : σ.Ty) : Prop :=
  ∃ ty, T p.root = some ty ∧ TypeLeads σ (tagsAt s ⟨p.root, []⟩) ty p.path el

/-- The place `p` is the word that holds a measure of a value steps lead to. -/
def PlaceWord (σ : StateSetting) (T : Root → Option σ.Ty) (s : Store) (p : Place) : Prop :=
  ∃ (d : Place) (el : σ.Ty) (w : Owned) (m : String) (z : Path), PlaceLed σ T s d el ∧ ownedAt s d = some w ∧
    σ.measurePath el w m = some z ∧ p = d.below z

end Kernel
