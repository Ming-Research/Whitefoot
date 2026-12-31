module

public import Whitefoot.TypeProof.Interfaces
public import Whitefoot.TypeProof.InputInventory
public import Whitefoot.TypeProof.PartTypes
public import Whitefoot.TypeProof.Names

/-! # The shared premises in the form typing reads them (#1560)

The inventory agreement of #1558, the lookup agreement of #1556 at names
written alone, and the site independence of `elabTy!`. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView)
open InputInventory (Agree)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}

/-- The inventory reads of the tables at the identities in `key`. -/
theorem agree (T : Tables pr l3 p m) :
    Agree (key p m) ((read p m).inventory pr l3) (Inventory.ofProgram pr l3 p) where
  find := T.inventory.find
  tables id h cap P hP := (T.properties id h cap).1 P hP
  places id h cap := (T.properties id h cap).2
  prelude _ := trivial
  host _ := trivial
  fields := T.inventory.fields

theorem stdRoot_read (p : Modules.Program) (m : ModId) :
    (read p m).program.stdRoot = p.stdRoot := by
  show (Modules.withEntries p []).stdRoot = p.stdRoot
  unfold Modules.withEntries
  split <;> rfl

theorem own_retained {f : FileId} {d : DeclView} (h : (f, d) ∈ moduleDecls p m) :
    retained p m m f d :=
  Or.inl ⟨rfl, h⟩

/-- A name written alone is covered in every record. -/
theorem single_covered (f : FileId) (r : Modules.RecordView) (u : NameUse)
    (h : u.path.single?.isSome = true) : SourceRecord.roleCovered f r u = true := by
  unfold SourceRecord.roleCovered
  rw [List.all_eq_true]
  intro dom _
  simp [SourceRecord.covered, h]

theorem single_lookup (L : Lookups pr l3 p m) {n : ModId} {f : FileId} {d : DeclView}
    (h : retained p m n f d) (u : NameUse) (hu : u.path.single?.isSome = true) :
    lookup (NameScope.of pr l3 (read p m).program n f d) u = lookup (NameScope.of pr l3 p n f d) u :=
  (L.names n f d h).2.2.2.2 u (single_covered f _ u hu)

/-- `elabTy!` reads no site. -/
theorem bang_eq {a b : NameScope} {pt : Point} {s : Modules.Site} {w : Modules.TyW}
    (h : elabTy a pt s w = elabTy b pt s w) : elabTy! a pt w = elabTy! b pt w := by
  have ha := PartTypes.type_site a pt s default w
  have hb := PartTypes.type_site b pt s default w
  rw [h] at ha
  have e : (elabTy a pt default w).toOption = (elabTy b pt default w).toOption := ha.symm.trans hb
  unfold elabTy!
  revert e
  cases elabTy a pt default w <;> cases elabTy b pt default w <;> simp [Except.toOption]

/-- `declaredTy` reads no site. -/
theorem declared_eq {a b : NameScope} {s : Modules.Site} {w : Modules.TyW}
    (h : elabTy a none s w = elabTy b none s w) : declaredTy a w = declaredTy b w := by
  have ha := PartTypes.type_site a none s default w
  have hb := PartTypes.type_site b none s default w
  rw [h] at ha
  have e : (elabTy a none default w).toOption = (elabTy b none default w).toOption := ha.symm.trans hb
  unfold declaredTy
  revert e
  cases elabTy a none default w <;> cases elabTy b none default w <;> simp [Except.toOption]

end Kernel.L3.ModuleInput
