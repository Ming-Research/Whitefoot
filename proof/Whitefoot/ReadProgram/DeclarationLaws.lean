module

public import Whitefoot.ReadProgram.LinkedSource
public import Whitefoot.ReadProgram.ParallelLaws
public import Whitefoot.ReadProgram.ComponentsProof
public import Whitefoot.ReadProgram.Unread
public import Whitefoot.StateRowsProof

@[expose] public section


namespace Kernel.ReadProgram.Declarations

variable (g : Given) (p : SourceProgram)

local notation "B" => (builtOf g p)
local notation "O" => (outerOf B)
local notation "P" => (rowInputs B O (selectedOf B))
local notation "I" => (chapterInput B O P)
local notation "S" => (stateParams B O P I)

theorem derived : ∀ d ∈ (B).source.decls, d.Readable := source_readable (g := g) (src := p)

theorem functions : ∀ f ∈ (B).source.fns, ∃ d ∈ (B).source.decls, d.prod = "fn_decl" ∧ readFn d = f :=
  source_functions (g := g) (src := p)

theorem functionKeys : ((B).source.fns.map SourceFn.name).Nodup := source_names (g := g) (src := p)

theorem component : ∀ f ∈ (B).source.fns, ∀ y, y ∈ (I).chapterSetting.component f.name ↔
    y = f.name ∨ (Relation.TransGen (SourceCalls P (B).source) f.name y ∧
      Relation.TransGen (SourceCalls P (B).source) y f.name) :=
  component_iff B O P (functionKeys g p)

theorem program : L3.ProgramInventory (I).inv := programInventory g p

theorem rowKeeps : RowKeeps (I).chapterSetting := (chapterInput_windows g p P (program g p)).1

theorem rowChanges : RowChanges (I).chapterSetting := (chapterInput_windows g p P (program g p)).2

theorem cells : LawfulCells (I).cells := ChapterInput.cells_lawful

end Kernel.ReadProgram.Declarations
