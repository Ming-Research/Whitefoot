module

public import Whitefoot.Realizes

/-!
# What a holder's reference may select

The tests the frame invariant of part L4 makes of each holder, and what the steps of
a path select, apart from the invariant and its induction (`Interface.lean`).
-/

@[expose] public section

namespace Kernel

section

variable {Ty : Type} [DecidableEq Ty]

theorem rowSels_none (steps : List RowStep) : rowSels steps none = none := by
  induction steps with
  | nil => rfl
  | cons s ss ih => exact ih

theorem rowSels_one (steps : List RowStep) (q : Place) :
    rowSels steps (some (.one q)) = some (.one (q.below (steps.map RowStep.part))) := by
  induction steps generalizing q with
  | nil => simp [rowSels, Place.below]
  | cons s ss ih =>
    change rowSels ss (some (.one (q.below [s.part]))) = _
    rw [ih]
    simp [Place.below]

/-- Whether the reference `held` that reference variable `x` of body `b` holds
selects places of `x`'s declared referent type's shape, or elements of its
element type's, but at the places of `holes` (`selFitsExcept`), with each
selecting key set still backed by live storage. At an external entry
the caller's handle is proved separately from the recorded selectors. -/
def heldFits (tc : TypeCells Ty) (store : Store) (holes : List Place) (b : Body Ty) (x : String) (held : Held)
    (backing : Held → Bool := selectorRootsLive store) : Bool :=
  match b.decl? x with
  | some (t, .ref) => selFitsExcept tc store holes t held.sel? && backing held
  | _ => false

/-- The typed-position test for one reference binding, an entry target
included. -/
def bindingTyped (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (act : ActId)
    (t : Ty) (x : String) : Bool :=
  match store.root? (.binding act x) with
  | some (.ref q _) => typedAt tc store rootTy t q
  | some (.range _ es _) =>
    match tc.elem t with
    | some e => es.all (typedAt tc store rootTy e)
    | none => false
  | _ => true

/-- Whether one reference binding holds a reference to a descriptor word. -/
def bindingWord (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (act : ActId)
    (t : Ty) (x : String) : Bool :=
  match store.root? (.binding act x) with
  | some (.ref q _) => wordTyped tc store rootTy t q
  | _ => false

/-- The typed positions of a valid holder. It may refer to a descriptor word
only where one of its locations says so (`Loc.mayWord`). -/
def holderTyped (tc : TypeCells Ty) (store : Store) (rootTy : Root → Option Ty) (b : Body Ty) (act : ActId)
    (h : Holder Ty) : Bool :=
  match b.decl? h.name with
  | some (t, .ref) => bindingTyped tc store rootTy act t h.name ||
    (h.targets.any (Loc.mayWord b) && bindingWord tc store rootTy act t h.name)
  | _ => true

end

end Kernel
