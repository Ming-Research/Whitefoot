module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.Repr
import all Init.Data.ToString.Extra
public meta import Whitefoot.FirstCase
public meta import Whitefoot.OwnLiterals
public import Whitefoot.FirstCase
public import Whitefoot.OwnLiterals
public import Whitefoot.WalkRealizes

/-!
# The first concurrent case as chapter 7 judges it

The two functions of `tests/programs/bound_context_block_end.wf` as bodies of
chapter 7, node for node the rows the construct table gives the program
(`firstCaseCode`), with the table's names for the bindings it makes for
itself. `firstCaseNodes` gives each point of that code its node, and
`firstCaseIns` the analysis's states on entry to the nodes, as literals, so
that a check of a step reads them and analyzes no body. The theorems at the
end are the kernel's checks of what `RealizesProgram` asks of the program
alone, and of the literals.

Each binding has a scope of its own, the last declared first
(`Interface/Constructs.lean`, `releaseParam`), so an edge's releases come in
the order STOR-3 gives them.
-/

@[expose] public section


namespace Kernel
namespace FirstCaseBody

/-- `main`'s bindings. -/
def cell : String := binderName "cell" [0]
def lower : String := hiddenName "lower" [1]
def upper : String := hiddenName "upper" [1]
def index : String := binderName "index" [1, 0]
def handle : String := binderName "handle" [1, 0, 0]
def pending : String := binderName "pending" [1, 0, 1]
def value : String := binderName "value" [1, 0, 2, 0]
def status : String := hiddenName "ret0" [2]

/-- `wait_until_set`'s bindings, beside its parameter `cell`. -/
def waitValue : String := binderName "value" [0, 0]
def waitResult : String := hiddenName "ret0" [1]

/-- A whole binding, and what a reference variable names. -/
def whole (x : String) : RPlace String := ⟨.binding x, []⟩
def through (r : String) : RPlace String := ⟨.binding r, [.deref]⟩

/-- A literal, and a value a node reads out of a binding. -/
def literal (v : Owned) : Src String := .leaf (.lit v)
def copied (x : String) : Src String := .leaf (.use (whole x) .bare)
def u64 (n : Int) : Owned := .int 64 false n

/-- The scopes an edge leaves: one for each binding, the last declared first. -/
def scopes (xs : List String) : Ev String := .scopeExit (xs.map fun x => [x])

/-- `main`: 0 creates the object; 1 and 2 are the counted loop's preheader and
header, 13 its update and 11 its exit; 3 shares the handle, 4 starts the call,
5 to 8 are the atomic statement, 9 joins `pending` and 10 ends the loop body's
scopes; 12 keeps the status and ends `cell`, and 14 returns it. -/
def main : Body String where
  locals := [(cell, "Shared<u64>", .own), (lower, "u64", .own), (upper, "u64", .own), (index, "u64", .own),
    (handle, "Shared<u64>", .own), (pending, "unit", .own), (value, "u64", .ref),
    (status, "std::process::ExitStatus", .own)]
  results := ["std::process::ExitStatus"]
  nodes := [
    { evs := [.share cell (literal (u64 0)) "u64"], succ := [1] },
    { evs := [.init lower (literal (u64 0)), .init upper (literal (u64 1)), .init index (copied lower)], succ := [2] },
    { evs := [.read (whole index), .branch (whole upper)], succ := [3, 11], counted := some index },
    { evs := [.handle handle (whole cell)], succ := [4] },
    { evs := [.start 1 [.use (whole handle) .move] (some pending)], succ := [5] },
    { evs := [.atomicBegin value (whole cell) {}], succ := [6] },
    { evs := [.assign (through value) (literal (u64 1)), scopes []], succ := [7] },
    { evs := [.atomicEnd value], succ := [8] },
    { evs := [scopes [value]], succ := [9] },
    { evs := [.joinOne pending], succ := [10] },
    { evs := [scopes [pending, handle]], succ := [13] },
    { evs := [scopes [index, upper, lower]], succ := [12] },
    { evs := [.init status (literal (exitStatusValue 0)), scopes [cell]], succ := [14] },
    { evs := [.assign (whole index) (.op "u64" [.use (whole index) .bare]), scopes []], back := some 2 },
    { evs := [.ret [copied status] none] }]

/-- `wait_until_set`: 0 to 3 are its atomic statement, whose guard reads the
state; 4 keeps the result and ends `cell`, and 5 returns it. -/
def waitUntilSet : Body String where
  params := [("cell", "Shared<u64>", .own)]
  locals := [(waitValue, "u64", .ref), (waitResult, "unit", .own)]
  results := ["unit"]
  nodes := [
    { evs := [.atomicBegin waitValue (whole "cell") { guard := [through waitValue] }], succ := [1] },
    { evs := [.assign (through waitValue) (literal (u64 2)), scopes []], succ := [2] },
    { evs := [.atomicEnd waitValue], succ := [3] },
    { evs := [scopes [waitValue]], succ := [4] },
    { evs := [.init waitResult (literal .unit), scopes ["cell"]], succ := [5] },
    { evs := [.ret [copied waitResult] none] }]

end FirstCaseBody

/-- The first case as chapter 7 judges it: `main`, then `wait_until_set`. -/
def firstCaseBodies : OwnProgram String := [FirstCaseBody.main, FirstCaseBody.waitUntilSet]

/-- The node each point of the construct table's code stands for. -/
def firstCaseNodes : List (SourcePt × (Nat × Nat)) :=
  let m := fun (pos : SPos) (phase : Nat) => ({ fn := "main", pos, phase } : SourcePt)
  let w := fun (pos : SPos) (phase : Nat) => ({ fn := "wait_until_set", pos, phase } : SourcePt)
  [(m [0] 0, (0, 0)), (m [1] 0, (0, 1)), (m [1] 2, (0, 2)), (m [1, 0, 0] 0, (0, 3)), (m [1, 0, 1] 0, (0, 4)),
   (m [1, 0, 2] 0, (0, 5)), (m [1, 0, 2, 0, 0] 0, (0, 6)), (m [1, 0, 2] 7, (0, 7)), (m [1, 0, 2] 8, (0, 8)),
   (m [1, 0, 1] 5, (0, 9)), (m [1, 0, 1] 6, (0, 10)), (m [1] (leavePhase 1), (0, 11)), (m [2] 0, (0, 12)),
   (m [1] 3, (0, 13)), (m [2] 4, (0, 14)), (w [0] 0, (1, 0)), (w [0, 0, 0] 0, (1, 1)), (w [0] 7, (1, 2)),
   (w [0] 8, (1, 3)), (w [1] 0, (1, 4)), (w [1] 4, (1, 5))]

/-- `firstCaseNodes` as the map the relation takes. -/
def firstCaseNodeOf (p : SourcePt) : Option (Nat × Nat) := (firstCaseNodes.find? (·.1 == p)).map (·.2)

/-- No separation is asked of the first case's facts. -/
def firstCaseNoFacts : Nat → Nat → Query String → Bool := fun _ _ _ => false

/-- The program captures no symbol, so any valuation serves. -/
def firstCaseValues : Valuation := fun _ => 0

/-- The analysis's states on entry to the nodes of each function. -/
def firstCaseInsList : List (List (Option (AState String))) :=
  [lit% (analyzeBody firstCaseCells (firstCaseNoFacts 0) FirstCaseBody.main).pass.ins,
   lit% (analyzeBody firstCaseCells (firstCaseNoFacts 1) FirstCaseBody.waitUntilSet).pass.ins]

def firstCaseIns (fn : Nat) (_ : Body String) : List (Option (AState String)) := (firstCaseInsList[fn]?).getD []

/-! ## The program's own premises -/

theorem firstCaseIns_eq : ∀ fn b, firstCaseBodies[fn]? = some b →
    firstCaseIns fn b = (analyzeBody firstCaseCells (firstCaseNoFacts fn) b).pass.ins := by
  have mains : firstCaseIns 0 FirstCaseBody.main =
      (analyzeBody firstCaseCells (firstCaseNoFacts 0) FirstCaseBody.main).pass.ins := by decide +kernel
  have waits : firstCaseIns 1 FirstCaseBody.waitUntilSet =
      (analyzeBody firstCaseCells (firstCaseNoFacts 1) FirstCaseBody.waitUntilSet).pass.ins := by decide +kernel
  intro fn b h
  match fn with
  | 0 => cases h; exact mains
  | 1 => cases h; exact waits
  | n + 2 => simp [firstCaseBodies] at h

/-- What `RealizesProgram` asks of the program alone holds of the first case. -/
theorem firstCase_static : staticPremises firstCaseCells firstCaseNoFacts firstCaseBodies = true := by
  decide +kernel

/-- No valid reference variable is one the counted loop may rebind. -/
theorem firstCase_rebound : noReboundHolders firstCaseCells firstCaseNoFacts firstCaseBodies = true := by
  decide +kernel

end Kernel
