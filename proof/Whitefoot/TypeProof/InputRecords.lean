module

public import Whitefoot.TypeProof.InputTables
public import Whitefoot.TypeProof.ModuleLookups

/-! # A module's own records in each restricted input (#1560)

Only the target module's lookup agreement is a premise. A supplier's own
records, read in its own restricted input, are its original records, so
its TYPE-6 inventory check is a check of the original inventory. The
records are read by #1556's `view_read`. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}

theorem ownDecls (src : SourceFormat p) (n : ModId) :
    moduleDecls (read p n).program n = moduleDecls p n :=
  (readData p n).moduleDeclsEq fun _ hf => view_read src (.inl hf)

theorem ownInventory (src : SourceFormat p) (n : ModId) :
    Modules.inventory (read p n).program n = Modules.inventory p n :=
  (readData p n).inventoryEq fun _ hf => view_read src (.inl hf)

theorem ownType6 (src : SourceFormat p) (n : ModId) :
    type6Inventory pr l3 (read p n).program n = type6Inventory pr l3 p n := by
  simp only [type6Inventory, ownInventory src n, ownDecls src n]

/-- Each checked module's original inventory passes TYPE-6. -/
theorem type6Clean {u : Modules.BoundUnit} (C : Checked pr l3 p u) {n : ModId}
    (hn : n ∈ p.unitModules) : type6Inventory pr l3 p n = [] := by
  rw [← ownType6 C.source n]
  exact (C.modules n hn).2.inventory

/-- In a checked module's original inventory, one spelling of one domain
class has one declaration. -/
theorem inventoryUnique {u : Modules.BoundUnit} (C : Checked pr l3 p u) {n : ModId}
    (hn : n ∈ p.unitModules) {x y : FileId × DeclView} (hx : x ∈ Modules.inventory p n)
    (hy : y ∈ Modules.inventory p n) (same : Names.key x.2 = Names.key y.2) : x = y :=
  Names.unique (Names.keys (type6Clean C hn)) hx hy same

end Kernel.L3.ModuleInput
