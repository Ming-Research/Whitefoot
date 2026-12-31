module

public import Whitefoot.ReadProgram.Parameters
public import Whitefoot.ChapterSettingProof.Layout
public import Whitefoot.SourceRowsProof

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem actual_cells (ok : (reader g std).Accepts p) :
    (reader g std).cells p = (project g p).input.cells :=
  (functions_read (calls_read ok)).2.2

theorem lawful_cells (ok : (reader g std).Accepts p) : LawfulCells ((reader g std).cells p) := by
  rw [actual_cells ok]
  exact ChapterInput.cells_lawful

theorem call_cells (ok : (reader g std).Accepts p) (w : Witness (reader g std)) (fn : String) (j : Nat) :
    LawfulCells (((w.realization p).states fn j).tc) := by
  change LawfulCells (((reader g std).nodeStates p fn j).tc)
  rw [cells ok]
  exact lawful_cells ok

theorem start_values (g : Given) (std : Modules.DirId) (p : SourceProgram) (start : EntryStart)
    (received : start.Formed) :
    StartArgsAreValues (P := SourcePt) ((reader g std).started p start received) :=
  siteCode_startArgsAreValues _

theorem window_rows (ok : (reader g std).Accepts p) :
    RowKeeps ((reader g std).setting p) ∧ RowChanges ((reader g std).setting p) := by
  have src := parallelSource (projected ok).1
  let r := project g p
  change RowKeeps r.input.chapterSetting ∧ RowChanges r.input.chapterSetting
  unfold Parallel.input r
  rw [src.2.1,src.1]
  exact chapterInput_windows g p _ (programInventory g p)

/-- The variant reader belongs to the inventory of this build. -/
def typedMaps (p : SourceProgram) (w : Witness (reader g std)) : Witness (reader g std) :=
  { staticMaps p w with
    variantOf := L3.variantOf (project g p).built.inv
    okTag := L3.okTag
    errTag := L3.errTag }

local instance matchCellEq : DecidableEq Ty := Ty.decEq

theorem cells_match (ok : (reader g std).Accepts p) (w : Witness (reader g std)) :
    letI := (reader g std).bodyTypes p
    CellsMatchTypes ((reader g std).cells p) (typedMaps p w).variantOf
      (typedMaps p w).okTag (typedMaps p w).errTag := by
  letI := (reader g std).bodyTypes p
  let b := (project g p).built
  rw [actual_cells ok]
  exact L3.actualCellsMatch b.inv L3.segmentOps.lengths fun t x requirement =>
    (b.carrying.carries (.owned t)).flatMap (Lifted.reads b.constantNames x requirement)

end Kernel.ReadProgram
