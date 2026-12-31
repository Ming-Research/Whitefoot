module

public import Whitefoot.TypeProof.InputArgumentRefine
public import Whitefoot.TypeProof.InputArgumentBindings
public import Whitefoot.TypeProof.InputArgumentApplications
public import Whitefoot.TypeProof.InputDeclReports

/-! # The argument reports of a module's input (#1660)

`argumentReports` prepends the typed list to ten readers of one declaration
and filters the whole by `constResolution`'s payloads. Each reader is equal
in the scope of a retained record, so the reports are equal for every typed
list. -/

@[expose] public section


namespace Kernel.L3.ModuleInput

open Modules (ModId FileId DeclView)
open InputInventory (flatMap_congr')

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
variable {u0 : Modules.BoundUnit}

theorem argumentReports_onto (P : Prem pr l3 p m u0) {n : ModId} {f : FileId} {d : DeclView}
    (ret : retained p m n f d) (s : List Staged) :
    argumentReports (NameScope.of pr l3 (read p m).program n f d) ((read p m).inventory pr l3) s =
      argumentReports (NameScope.of pr l3 p n f d) (Inventory.ofProgram pr l3 p) s := by
  have h : Kept pr l3 p m (NameScope.of pr l3 p n f d) := ⟨n, f, d, ret, rfl⟩
  have k1 := groupFaults_eq P ret
  have k2 := applicationFaults_onto P h
  have k3 := applicationBoundFaults_onto P h
  have k4 : (NameScope.of pr l3 p n f d).d.entries.flatMap
        (entryArgumentFaults (onto (read p m).program (NameScope.of pr l3 p n f d))
          ((read p m).inventory pr l3)) =
      (NameScope.of pr l3 p n f d).d.entries.flatMap (entryArgumentFaults (NameScope.of pr l3 p n f d)
        (Inventory.ofProgram pr l3 p)) :=
    flatMap_congr' fun e he => entryArgumentFaults_onto P h he
  have k5 := bindingFaults_onto P h
  have k6 := entryFaults_onto P h
  have k7 := rawArgsOf_onto P h
  have k8 := initializerArgumentFaults_onto P h
  have k9 := writtenType8Faults_onto P h
  have k10 := constResolution_eq P ret
  have e : NameScope.of pr l3 (read p m).program n f d =
      onto (read p m).program (NameScope.of pr l3 p n f d) := rfl
  rw [e] at k1 k10 ⊢
  unfold argumentReports
  dsimp only
  simp only [onto_d] at k1 ⊢
  rw [k1, k2, k3, k4, k5, k6, k7, k8, k9, k10]

end Kernel.L3.ModuleInput

namespace Kernel

/-- The argument reports of a module's input equal the original program's. -/
theorem moduleArgumentReports : ModuleArgumentReports := by
  intro pr l3 p u C m hm L E T _ O f d hd s
  exact L3.ModuleInput.argumentReports_onto ⟨C, L, E, T, O, hm⟩ (L3.ModuleInput.own_retained hd) s

end Kernel
