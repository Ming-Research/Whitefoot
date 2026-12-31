module

public import Whitefoot.LayoutWords
public import Whitefoot.LedPlaces
public import Whitefoot.Realizes

/-!
# The types of the setting that chapter 7's typed places have

Chapter 7 types a place of a store by its cells (`RowEdit.addressTy`), from the
types of the roots. The state follows a place by steps of the types of its setting
(`PlaceLed`). `StepsCover` says that each step of the first is one of the second,
under a map `placeTy` from the setting's types of values in places to chapter 7's.

The map of a reader (`Reader.ownType`) also has the types of the runs that
reference parameters name [REF-4]. No place holds a run, and a run has no storage
below which its elements lie, so the steps of its type are not those of the cells.
`placeTy` therefore leaves the runs out, and `PlaceTypes.one` relates the two maps.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting} {Ty P : Type}

/-- Each part chapter 7's cells give a type of a value in a place is one that a step
of the setting's type leads to, and each descriptor word is one the setting names.
`TypesMatch` says the converse of the parts.

- `parts`: a field, or a payload field of the variant the value holds.
- `slots`: an element, or a map's entry.
- `layout`: slots start at the value itself for a projection, or in the storage's
  slots part. Either path leaves an index in every physical element address.
- `words`: a word a reference may refer to [TYPE-2]. -/
structure StepsCover (σ : StateSetting) (tc : TypeCells Ty) (placeTy : σ.Ty → Option Ty) : Prop where
  parts : ∀ (t : σ.Ty) (s v : Ty) (w : Owned) (i : Nat), placeTy t = some s →
    (tc.primitive s || tc.handle s) = false → tc.elem s = none → partTy tc s w i = some v →
    ∃ u, placeTy u = some v ∧ TypeStep σ w.tag? t [i] u
  slots : ∀ (t : σ.Ty) (s v : Ty) (tag : Option Nat) (k : Nat), placeTy t = some s →
    (tc.primitive s || tc.handle s) = false → tc.elem s = some v →
    ∃ u, placeTy u = some v ∧ TypeStep σ tag t [Layout.slots, k] u
  layout : ∀ t, σ.slotsPath t = [] ∨ σ.slotsPath t = [Layout.slots]
  words : ∀ (t : σ.Ty) (s : Ty) (z : Path), placeTy t = some s → wordPath tc s z = true → σ.word t z = true

/-- Each step of a type of a value in a place is one chapter 7's cells have: to a
field, or to a payload field of the variant the tag selects, or to a slot of a
storage or a map. So a place steps lead to from a typed place is typed as well. -/
def StepsWithin (σ : StateSetting) (tc : TypeCells Ty) (placeTy : σ.Ty → Option Ty) : Prop :=
  ∀ (t : σ.Ty) (s : Ty) (tag : Option Nat) (p : Path) (u : σ.Ty), placeTy t = some s → TypeStep σ tag t p u →
    ∃ v, placeTy u = some v ∧ (tc.primitive s || tc.handle s) = false ∧
      ((∃ i, p = [i] ∧ tc.elem s = none ∧
          ∀ w : Owned, w.tag?.isSome = true → w.tag? = tag → partTy tc s w i = some v) ∨
        ∃ k, p = [Layout.slots, k] ∧ tc.elem s = some v)

/-- The locations and index calculation that connect a lookup on a stored
type to chapter 7. The slot of a projected range has no such descriptor, and an
offset into a run of segments selects no slot. A map has entries and no elements. -/
structure WindowSteps (σ : StateSetting) (tc : TypeCells Ty) (placeTy : σ.Ty → Option Ty) : Prop where
  len : ∀ t a p, σ.measurePath t a "len" = some p → p = [Layout.len]
  support : ∀ t a z p, p ∈ σ.layoutSupport t a (.slot z) → p = [Layout.cap] ∨ p = [Layout.head]
  physical : ∀ t u a z k, placeTy t = some u → σ.slot t a z = some k →
    σ.toRelSetting.slotPath t k = [Layout.slots, k] ∧ 0 ≤ z ∧
    (∀ h c, a.wordAt Layout.head = some h → a.wordAt Layout.cap = some c →
      (tc.subscript u).slot h c z.toNat = k) ∧
    (tc.window u = true → ∀ l, a.wordAt Layout.len = some l → z.toNat < l)
  single : ∀ t u a z k, placeTy t = some u → σ.slot t a z = some k → tc.segmented u = false
  plain : ∀ t u, placeTy t = some u → (σ.element t).isSome = true → tc.keyed u = false

/-- A word a reference may name, a measure or another descriptor word, is one of the
first three parts of its value, or in a table of words that is a part. No step of the
value's type leads to that part, or into it. -/
def WordsApart (σ : StateSetting) : Prop :=
  ∀ (ty : σ.Ty) (a : Owned) (z : Path), ((∃ m, σ.measurePath ty a m = some z) ∨ σ.word ty z = true) →
    ∃ i rest, z = i :: rest ∧ (rest = [] → i < Layout.slots) ∧ rest.length ≤ 1 ∧
      ∀ tag p el, TypeStep σ tag ty p el → pathsApart p [i] = true

/-- The setting has a type for each type chapter 7 gives a root of a store
(`stackRootTy`), and its steps are the cells' (`steps`, `within`).

- `windows`: the physical descriptor words and slots of a stored window.
- `apart`: no step of a type reaches one of its words, or the table one is in.
- `word`: a descriptor word's type, to which no more than a word belongs.
- `one`: the type that steps lead to is the one a parameter's reference names,
  where chapter 7 has one type for the two.
- `bindings`, `atomics`: the bindings that hold values, and the states atomic
  statements open.
- `constants`, `caller`: the named constants, and what the entry's caller holds. -/
structure PlaceTypes (σ : StateSetting) (tc : TypeCells Ty) (ownType placeTy : σ.Ty → Option Ty)
    (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty) : Prop where
  steps : StepsCover σ tc placeTy
  within : StepsWithin σ tc placeTy
  windows : WindowSteps σ tc placeTy
  apart : WordsApart σ
  word : ∃ u, placeTy u = some tc.word
  one : ∀ (t u : σ.Ty) (s : Ty), ownType t = some s → placeTy u = some s → t = u
  bindings : ∀ b ∈ prog, ∀ x t, b.decl? x = some (t, .own) → ∃ u, placeTy u = some t
  atomics : ∀ b ∈ prog, ∀ x ∈ b.atomicBinders, ∀ t, b.decl? x = some (t, .ref) → ∃ u, placeTy u = some t
  constants : ∀ b ∈ prog, ∀ c ∈ b.consts, ∃ u, placeTy u = some c.2
  caller : ∀ x t, nodeOf.caller x = some t → ∃ u, placeTy u = some t

end Kernel
