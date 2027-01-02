module

public import Whitefoot.ReadProgram.Diagnostics
public import Whitefoot.ReadRecords.ProgramProof
public import Whitefoot.TypeProof.BoundaryGroups

@[expose] public section


namespace Kernel.ReadProgram
open Modules (BoundUnit ModId FileId DeclView)
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

private theorem pending {u : BoundUnit} {raw : Modules.Program} {walk : Modules.EntryWalk L3.NominalDemand}
    (h : Modules.finishEntry g.modules (checks g) (suppliedByBuild std) raw u walk = []) :
    ∀ m ∈ u.modules, Modules.pendingDecls raw (suppliedByBuild std) m = [] := by
  unfold Modules.finishEntry at h
  simp only [List.map_eq_nil_iff,List.append_eq_nil_iff] at h
  exact List.flatMap_eq_nil_iff.mp h.1.1

theorem composition (ok : (reader g std).Accepts p) :
    ∃ u, L3.ModulesPass g.modules g.types selectReport (ReadRecords.readProgram p) u ∧
      ∀ m ∈ u.modules, Modules.pendingDecls (typedProgram g p) (suppliedByBuild std) m = [] := by
  have selected : selectedComposition g p = true := (Bool.and_eq_true_iff.mp ok.read).2
  have root : p.stdRoot = std := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok.read).1).1).1
  subst std
  let raw := typedProgram g p
  have checked : Modules.check g.modules g.fuel selectReport (chapter6Judgments g.modules g.types)
    (checks g) (suppliedByBuild p.stdRoot) raw g.entry = .accept := ok.modules
  unfold Modules.check at checked
  cases bound : Modules.boundUnit raw with
  | input | reject => rw [bound] at checked; contradiction
  | ok u =>
    rw [bound] at checked
    refine ⟨u,?_⟩
    have finish (pass : Modules.unitVerdicts g.modules selectReport
        (chapter6Judgments g.modules g.types) raw u.modules [] = none) :
        L3.ModulesPass g.modules g.types selectReport (ReadRecords.readProgram p) u :=
      ⟨⟨selects,bound,pass⟩,ReadRecords.readProgram_format p⟩
    dsimp only at checked
    split at checked
    · contradiction
    cases named : Modules.namedEntries raw with
    | nil =>
      dsimp only [selectedComposition] at selected
      change Modules.boundUnit (typedProgram g p) = _ at bound
      rw [bound] at selected
      change Modules.namedEntries (typedProgram g p) = [] at named
      cases entry : entryOf g (typedProgram g p) with
      | none => rw [entry] at selected; contradiction
      | some fn =>
        rw [entry] at selected
        simp only [named,List.any_nil,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,
          Option.isNone_iff_eq_none,List.isEmpty_iff] at selected
        exact ⟨finish selected.1.1,pending selected.2⟩
    | cons e es =>
      rw [named] at checked
      dsimp only [Modules.composeEntries] at checked
      split at checked
      · contradiction
      rename_i verdict
      refine ⟨finish verdict,?_⟩
      split at checked
      · split at checked
        · contradiction
        · rename_i clean
          have nil := (selects.2.2 _).mp clean
          exact pending (List.flatMap_eq_nil_iff.mp nil _ (List.mem_map_of_mem List.mem_cons_self))
      · contradiction

theorem inventory_clean (ok : (reader g std).Accepts p)
    {m : ModId} (mem : m ∈ (ReadRecords.readProgram p).unitModules) :
    type6Inventory g.modules g.types (ReadRecords.readProgram p) m = [] := by
  obtain ⟨u,pass,_⟩ := composition ok
  exact (moduleReportSources _ _ _ _ _ pass m mem).2.inventory

end Kernel.ReadProgram
