import Whitefoot.Value
import Whitefoot.Store
import Whitefoot.Step
import Whitefoot.Strand
import Whitefoot.Execution
import Whitefoot.Heap
import Whitefoot.Objects
import Whitefoot.Interpreter
import Whitefoot.Statements
import Whitefoot.TypeCells
import Whitefoot.Places
import Whitefoot.Ownership
import Whitefoot.References
import Whitefoot.Release
import Whitefoot.Realizes
import Whitefoot.Interface.Relations
import Whitefoot.Interface.Constructs
import Whitefoot.OwnStatements
import Whitefoot.Modules.View
import Whitefoot.Modules.Graph
import Whitefoot.Modules.Inventory
import Whitefoot.Modules.Resolution
import Whitefoot.Modules.Correspondence
import Whitefoot.Modules.Composition
import Whitefoot.Modules.Statements

/-!
The model of the redesigned specification in `spec/next/`, one part per
chapter (`research/investigations/spec-redesign/SKELETON.md`, "The Lean
model"). Part L1 is the machine of chapter 2 and its interpreter; part L4
the places, ownership, releases and references of chapter 7, with what it
gives the construct table and the relation language under `Interface/`;
part L13, under `Modules/`, is chapter 5's module graph, packages, module
verdicts and composition.
`Whitefoot/coverage.txt` lists what each part covers, and
`Whitefoot/theorems.txt` its statements and which are proved.
-/
