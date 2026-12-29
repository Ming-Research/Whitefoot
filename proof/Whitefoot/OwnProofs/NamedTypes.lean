import Whitefoot.OwnProofs.NamedSelections

/-! # Physical typing at an ordered access

A declaration is needed only at the root being inspected. The parent
values along the route are supplied by the store before this access.
-/

namespace Kernel.MemberSelections
open RowEdit

variable {g : Root → Root} {ok : Held → Prop} {s t : Store}
  {rt vt : Root → Option Ty}

theorem routeNamed (seen : NamedAs g ok s t) (tc : TypeCells Ty) (q : Place) (ty : Ty) (ps : Path) :
    route tc t (q.renamed g) ty ps = route tc s q ty ps := by
  cases ps with
  | nil => rfl
  | cons i rest =>
    simp only [route, seen.get]
    split
    · rfl
    · split
      · cases s.get? q with
        | none => rfl
        | some h =>
          cases h with
          | owned v =>
            simp only [Option.map_some, Held.renamed]
            cases partTy tc ty v i with
            | none => rfl
            | some child => exact routeNamed seen tc (q.below [i]) child rest
          | _ => rfl
      · cases rest with
        | nil => rfl
        | cons j tail =>
          by_cases hi : (i == Layout.slots) = true
          · simp only [hi, ite_true]
            exact routeNamed seen tc (q.below [i, j]) _ tail
          · simp [hi]
termination_by ps.length

theorem address (seen : NamedAs g ok s t) (tc : TypeCells Ty) (q : Place)
    (decl : vt (g q.root) = rt q.root) :
    addressTy tc t vt (q.renamed g) = addressTy tc s rt q := by
  unfold addressTy
  simp only [Place.renamed, decl]
  cases rt q.root with
  | none => rfl
  | some ty => exact routeNamed seen tc ⟨q.root, []⟩ ty q.path

theorem storage (seen : NamedAs g ok s t) (tc : TypeCells Ty) (q : Place)
    (decl : vt (g q.root) = rt q.root) :
    storageAt tc t vt (q.renamed g) = storageAt tc s rt q := by
  unfold storageAt
  rw [address seen tc q decl]

theorem lengthNamed (seen : NamedAs g ok s t) (tc : TypeCells Ty) (q : Place)
    (decl : vt (g q.root) = rt q.root) :
    lengthPlace tc t vt (q.renamed g) = lengthPlace tc s rt q := by
  have above : ∀ ps, storageAt tc t vt ⟨g q.root, ps⟩ = storageAt tc s rt ⟨q.root, ps⟩ :=
    fun ps => storage seen tc ⟨q.root, ps⟩ decl
  simp only [lengthPlace, seen.get, Place.renamed, above]
  cases s.get? q with
  | none => rfl
  | some h => cases h <;> rfl

theorem wordNamed (seen : NamedAs g ok s t) (tc : TypeCells Ty) (q : Place)
    (decl : vt (g q.root) = rt q.root) :
    wordPos tc t vt (q.renamed g) = wordPos tc s rt q := by
  have above : ∀ ps, addressTy tc t vt ⟨g q.root, ps⟩ = addressTy tc s rt ⟨q.root, ps⟩ :=
    fun ps => address seen tc ⟨q.root, ps⟩ decl
  simp only [wordPos, Place.renamed, above]

theorem parent (seen : NamedAs g ok s t) (tc : TypeCells Ty) (z : Sel) (a : StepR Ty)
    (decl : vt (g z.storage.root) = rt z.storage.root) :
    parentFits tc t vt (renamed g z) a = parentFits tc s rt z a := by
  have addr := address seen tc z.storage decl
  have store := storage seen tc z.storage decl
  have len : ∀ ps, lengthPlace tc t vt ((z.storage.renamed g).below ps) =
      lengthPlace tc s rt (z.storage.below ps) :=
    fun ps => lengthNamed seen tc (z.storage.below ps) decl
  cases z with
  | one p =>
    simp only [Sel.storage] at addr store
    cases a <;> simp only [renamed, parentFits, slotBase, StepR.baseTy?, addr, store, seen.get]
    all_goals
      cases addressTy tc s rt p <;> cases s.get? p with
      | none => rfl
      | some h => cases h <;> rfl
  | elems b es =>
    simp only [Sel.storage] at store len
    cases a <;> simp only [renamed, parentFits, slotBase, StepR.baseTy?, store, List.length_map, len]

theorem freshNamed (seen : NamedAs g ok s t) (inj : ∀ a b, g a = g b → a = b)
    (tc : TypeCells Ty) (v : Valuation) (z : Sel) (a : StepR Ty)
    (decl : vt (g z.storage.root) = rt z.storage.root) :
    freshStep tc v t vt (renamed g z) a = (freshStep tc v s rt z a).map (renamed g) := by
  unfold freshStep
  rw [parent seen tc z a decl]
  split
  · exact formed seen inj _ _ _ _
  · rfl

theorem edit (seen : NamedAs g ok s t) (c : Ctx Ty) (a : Access) (p : RPlace Ty)
    (decl : vt (g a.place.root) = rt a.place.root) :
    editTyped c t vt (a.renamed g) p = editTyped c s rt a p := by
  have above : storageAt c.tc t vt ⟨g a.place.root, a.place.path.dropLast⟩ =
      storageAt c.tc s rt ⟨a.place.root, a.place.path.dropLast⟩ :=
    storage seen c.tc ⟨a.place.root, a.place.path.dropLast⟩ decl
  have placed : ∀ ty, selectionPlaced c.tc t vt ty (.one (a.place.renamed g)) =
      selectionPlaced c.tc s rt ty (.one a.place) := by
    intro ty
    simp only [selectionPlaced, selectionTyped, address seen _ _ decl, wordNamed seen _ _ decl]
  simp only [editTyped, Access.renamed, placed, address seen _ _ decl]
  simp only [Place.renamed, above]

#print axioms freshNamed
#print axioms edit

end Kernel.MemberSelections
