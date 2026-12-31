module

public import Whitefoot.State

/-!
# The parts of a value that steps of its type lead to

A program names a part of a value by steps of the value's type: a field, a field
of the variant it holds, an element. `walkPath` takes such steps at the integers the
subscripts have, and finds an element's slot by the words of the layout and the
length. `TypeLeads` says only that steps of the type lead to a path: an element is
any slot of the slot sequence, selected by an offset now or not. So a change of
those words leaves it, and a reference formed to a slot that no offset selects any
longer still refers to such a part. A reference argument may also name the
entry of a map. Its physical slot is a step of the map's type even though
`walkPath` has no subscript for keys.
-/

@[expose] public section


namespace Kernel

/-- One step of the type `ty` reaches the part `t`, of the type `el`, of a value
with the tag `tag`. -/
inductive TypeStep (σ : StateSetting) (tag : Option Nat) (ty : σ.Ty) : Path → σ.Ty → Prop
  | field (f : String) (i : Nat) (el : σ.Ty) : σ.field ty f = some (i, el) → TypeStep σ tag ty [i] el
  | payload (vn f : String) (vs : List String) (i : Nat) (el : σ.Ty) : σ.variants ty = some vs →
      σ.payloadField ty vn f = some (i, el) → tag.isSome = true → indexIn vn vs = tag → TypeStep σ tag ty [i] el
  | slot (k : Nat) (el : σ.Ty) : σ.element ty = some el → TypeStep σ tag ty (σ.toRelSetting.slotPath ty k) el
  | entry (k : Nat) (el : σ.Ty) : σ.entry ty = some el → TypeStep σ tag ty (σ.toRelSetting.slotPath ty k) el

/-- Steps of the type `ty` lead to the path `q`, which has the type `el`, in a
value whose parts have the tags `tags`. -/
inductive TypeLeads (σ : StateSetting) : (Path → Option Nat) → σ.Ty → Path → σ.Ty → Prop
  | nil (tags : Path → Option Nat) (ty : σ.Ty) : TypeLeads σ tags ty [] ty
  | cons {tags : Path → Option Nat} {ty : σ.Ty} (t q : Path) (mid el : σ.Ty) : TypeStep σ (tags []) ty t mid →
      TypeLeads σ (fun r => tags (t ++ r)) mid q el → TypeLeads σ tags ty (t ++ q) el

/-- The type of a descriptor word: its values are the unsigned 64-bit integers, and
steps lead to no part of one. -/
structure WordType (σ : StateSetting) (ty : σ.Ty) : Prop where
  whole : ∀ tag p el, ¬ TypeStep σ tag ty p el
  typed : ∀ v, σ.typed v ty = v.isInt 64 false

/-- The tag of the value at each path of a value. -/
def tagsIn (a : Owned) : Path → Option Nat := fun p => (a.at? p).bind Owned.tag?

/-- The tag of the variant a store holds at a place. -/
def tagAt (s : Store) (p : Place) : Option Nat := (ownedAt s p).bind Owned.tag?

/-- The tags of the values at each path below a place of a store. -/
def tagsAt (s : Store) (b : Place) : Path → Option Nat := fun p => tagAt s (b.below p)

/-- Steps of the type `tu` lead in the store from the place `u` to `x`, of the type `tx`. -/
def LedFrom (σ : StateSetting) (s : Store) (u : Place) (tu : σ.Ty) (x : Place) (tx : σ.Ty) : Prop :=
  ∃ q, x = u.below q ∧ TypeLeads σ (tagsAt s u) tu q tx

/-- The places a reference to the type `ty` selects, each with the type of what
it holds. -/
def Held.typedPlaces {σ : StateSetting} (ty : σ.Ty) : Held → List (Place × σ.Ty)
  | .owned _ => []
  | .ref p _ => [(p, ty)]
  | .range _ es _ => (σ.element ty).toList.flatMap fun el => es.map fun p => (p, el)

end Kernel
