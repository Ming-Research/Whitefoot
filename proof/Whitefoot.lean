import Whitefoot.Value
import Whitefoot.Store
import Whitefoot.Step
import Whitefoot.Strand
import Whitefoot.Execution
import Whitefoot.Heap
import Whitefoot.Objects
import Whitefoot.Interpreter
import Whitefoot.Statements
import Whitefoot.RelSetting
import Whitefoot.Relation
import Whitefoot.RelMeaning
import Whitefoot.Contract
import Whitefoot.RelStatements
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
model"). Part L1 is the machine of chapter 2 and its interpreter. Part L7 is
the relation language of chapter 10, read on L1's values and places, with
what other chapters give it collected in `RelSetting` and `PlaceCtx`. Part
L13, under `Modules/`, is chapter 5's module graph, packages, module verdicts
and composition.
`Whitefoot/coverage.txt` lists what each part covers, and
`Whitefoot/theorems.txt` its statements and which are proved.
-/
