module

public import Whitefoot.ReadProgram.Callables

/-!
# What reading a clause asks of a program (MSR-1, REL-5, CONST-1)

A measure is told from a field by the type before it, so a clause is read in a setting
that has the program's types and constants. The invariants its types carry are read in
the same setting (`Carries.lean`).
-/

@[expose] public section


namespace Kernel.ReadProgram

/-- The relations' setting of the program's types and constants, which is all
that reading the measure of a clause asks for. -/
def Built.relationInput (b : Built) : ChapterInput where
  inv := b.inv
  symbolicLayout _ := (1, 1)
  order := {}
  consts := constantTable b.constants
  rowPaths _ _ := []
  rowWrites _ := []
  rowOp _ := none
  constructed _ _ := none
  rowRefs _ := []
  component _ := []
  Carried := Empty
  carries _ := []
  carriedClause := Empty.elim
  accessible _ _ := true
  partDepth := 0

/-- The names of the program's constants in the source. -/
def Built.constantNames (b : Built) : List String := b.constants.map (constantName ·.id)

end Kernel.ReadProgram
