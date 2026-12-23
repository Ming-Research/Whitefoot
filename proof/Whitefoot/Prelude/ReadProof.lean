import Whitefoot.SyntaxProof.Compose
import Whitefoot.Prelude.ReadBytes
import Whitefoot.Prelude.ReadItems
import Whitefoot.Prelude.ReadTokens
import Whitefoot.Prelude.Statements

/-!
# The literal inventory is the reader's result

The fence's bytes form the tokens of its literal items (`ReadBytes.lean`),
each token is legal (`ReadTokens.lean`) and each item is a derivation of
`item` (`ReadItems.lean`), so the recognizer gives those items
(`derive_tree`), and the kernel reads them as the inventory.
-/

namespace Kernel.Prelude

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The recognizer's tree of the fence is that of its items. -/
theorem fence_parses : parseFence functionLines = some (.node "program" (CTree.toTreeList fenceItems)) := by
  unfold parseFence
  rw [fence_bytes, formsTo_eq fence_forms]
  simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some,
    derive_tree recognitionExact grammarUnambiguous fence_tokens fence_derives]

/-! ## The records -/

-- The records have no decidable equality, so the kernel compares the two
-- sides by reduction; the elaborator does not try to.
private theorem items_read : (CTree.toTreeList fenceItems).mapM readFunction = some functions := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_, lhs, _) := (← Lean.instantiateMVars (← goal.getType)).eq? | Lean.throwError "not an equation"
    goal.assign (← Lean.Meta.mkEqRefl lhs)

private theorem names_once :
    (!functions.isEmpty && (functions.map (·.name)).eraseDups == functions.map (·.name)) = true := by
  decide +kernel

/-- The literal inventory is the reader's result on the fence. -/
theorem inventoryAgreement : InventoryAgreement := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  unfold readFunctions
  rw [fence_parses]
  simp only [Option.bind_eq_bind, Option.bind_some, Tree.kids, items_read, names_once, guard, ↓reduceIte,
    Option.pure_def]

end Kernel.Prelude
