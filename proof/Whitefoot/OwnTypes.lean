module

public import Whitefoot.Ownership
public import Whitefoot.StateTypes
public import Whitefoot.Realizes

/-!
# The types of one program in two views

Chapters 8, 10 and 11 read a program's types from a setting (`StateSetting`),
and chapter 7 reads them from type cells (`TypeCells`). A reader gives both,
with a map from the first to the second (`Reader.ownType`). The trusted base
states the types and the invariants of the objects an execution starts with through that map
(`StatesMeet`), since the objects' types are chapter 7's (`StartTyped`), and an
atomic statement assumes the invariants of the type the setting gives.
`TypesMatch` and `BindingsMatch` say that the map is right, so that the two
speak of one type.
-/

@[expose] public section


namespace Kernel

variable {σ : StateSetting} {Ty : Type}

/-- The value `w` at the root `root` satisfies each invariant the type `ty`
carries, read in the store `store` [INV-2]. -/
def InvariantsMet (σ : StateSetting) (history : σ.History) (store : Store) (root : Root) (w : Owned) (ty : σ.Ty) :
    Prop :=
  ∀ c ∈ σ.carries ty,
    Holds σ.toRelSetting
      { entry := store, now := store, history,
        roots := [{ name := (σ.carriedClause c).1, root, held := .owned w, ty }] }
      (σ.carriedClause c).2

/-- The values accepted at two types agree when chapter 7 gives them
the same type. The order of the types is arbitrary. -/
def TypedValuesMatch (σ : StateSetting) (ownType : σ.Ty → Option Ty) : Prop :=
  ∀ (t u : σ.Ty) (s : Ty), ownType t = some s → ownType u = some s →
    ∀ w : Owned, typedHeld σ (.owned w) t = true → typedHeld σ (.owned w) u = true

/-- The map `ownType` gives a type of the setting chapter 7's type for it.

- `invariants`: types it gives one type have the same invariants, so a value
  that satisfies those of one satisfies those of the other.
- `typed`: types it gives one type have the same values.
- `state_injective`: each shared state type has at most one preimage.
- `states`: it gives the state of a handle's object the type the cells give
  it, and gives it one [SHARE-1].
- `fields`, `payloads`, `elements`: it gives each part of a type the type the
  cells give that part (`stepTy`), so it gives a place's type the type
  chapter 7 gives the place, where it does so for the binding the place starts
  from (`BindingsMatch`).
- `ranges`: a type whose elements a range reference may name in chapter 7
  (`TypeCells.rangeElem?`) has elements in the setting too, which `elements`
  then types. A reference to a range of no elements has them as well. -/
structure TypesMatch (sp : SourceStateParams σ) (tc : TypeCells Ty) (ownType : σ.Ty → Option Ty) : Prop where
  invariants : ∀ (t u : σ.Ty) (s : Ty), ownType t = some s → ownType u = some s →
    ∀ (history : σ.History) (store : Store) (root : Root) (w : Owned),
      InvariantsMet σ history store root w t → InvariantsMet σ history store root w u
  typed : TypedValuesMatch σ ownType
  /-- Two names of one shared object open its state at the same type. -/
  state_injective : ∀ (h s : Ty) (t u : σ.Ty), tc.state h = some s →
    ownType t = some s → ownType u = some s → t = u
  states : ∀ (t u : σ.Ty) (h : Ty), ownType t = some h → sp.stateOf t = some u →
    ∃ s, ownType u = some s ∧ tc.state h = some s
  fields : ∀ (t u : σ.Ty) (s : Ty) (name : String) (i : Nat), ownType t = some s → σ.field t name = some (i, u) →
    ∃ v, ownType u = some v ∧ stepTy tc s (.field i) = some v
  payloads : ∀ (t u : σ.Ty) (s : Ty) (names : List String) (variant name : String) (k i : Nat),
    ownType t = some s → σ.variants t = some names → indexIn variant names = some k →
    σ.payloadField t variant name = some (i, u) →
    ∃ v, ownType u = some v ∧ stepTy tc s (.payload k i) = some v
  elements : ∀ (t u : σ.Ty) (s : Ty), ownType t = some s → σ.element t = some u →
    ∃ v, ownType u = some v ∧ tc.elem s = some v
  ranges : ∀ (t : σ.Ty) (s e : Ty), ownType t = some s → tc.rangeElem? s = some e → (σ.element t).isSome = true

/-- Each binding of the function `f` that its body `b` of chapter 7 declares
has there the type `ownType` gives the binding's own type, or a reference's
referent's. The bindings' types are those the source fixes
(`typeEquations`), the entry's parameters among them, with some type for each
page it selects (`PageTypes`). -/
def BindingsMatch (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (ownType : σ.Ty → Option Ty)
    (f : SourceFn) (b : Body Ty) : Prop :=
  ∃ (rootTy : String → Option σ.Ty) (pageTy : σ.Ty → Option σ.Ty),
    PageTypes pageTy ∧ AllGiven (typeEquations prm sp src f rootTy pageTy) ∧
    ∀ (x : String) (t : σ.Ty) (s : Ty) (mode : BindMode), rootTy x = some t → b.decl? x = some (s, mode) →
      (match mode with
        | .own => some t
        | .ref => σ.referent t).bind ownType = some s

end Kernel
