import Whitefoot.Value
import Whitefoot.Store
import Whitefoot.Step
import Whitefoot.Strand
import Whitefoot.Execution
import Whitefoot.Heap
import Whitefoot.Objects
import Whitefoot.Interpreter
import Whitefoot.Statements
import Whitefoot.Interfaces
import Whitefoot.RelLink
import Whitefoot.Boundary
import Whitefoot.Graph
import Whitefoot.Effects
import Whitefoot.Calls
import Whitefoot.Match
import Whitefoot.Judge
import Whitefoot.Host
import Whitefoot.Realize
import Whitefoot.CallStatements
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
model"). Part L1 is the machine of chapter 2 and its interpreter; part L6
is chapter 9's calls, effect rows, recursion and tail calls, forwarding and
host execution events, with the host call layer of appendix B; part L13,
under `Modules/`, is chapter 5's module graph, packages, module verdicts and
composition.
`Whitefoot/coverage.txt` lists what each part covers, and
`Whitefoot/theorems.txt` its statements and which are proved.
-/
