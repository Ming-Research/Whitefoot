import Whitefoot.SyntaxProof.Compose
import Whitefoot.SyntaxProof.LiteralRecord
import Whitefoot.SyntaxProof.WorkedBytes
import Whitefoot.Prelude.ReadData
import Whitefoot.Prelude.Statements

/-!
# The literal inventory is the reader's result

The kernel checks that raw formation of the fence's bytes gives the tokens
of its literal items, that each item is a derivation of `item`, and that
each spelling is a legal token. Then the recognizer gives those items
(`derive_tree`), and the kernel reads them as the inventory.
-/

namespace Kernel.Prelude

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## The bytes -/

private theorem lines_eq : functionLines = fenceLines.map String.ofList := by decide +kernel

/-- The fence's bytes are the literal ones. -/
theorem fence_bytes : bytesOf ("\n".intercalate functionLines) = fenceBytes := by
  unfold bytesOf
  rw [lines_eq, String.toList_intercalate, List.map_map, newline_toList,
    show (String.toList ∘ String.ofList) = id from funext fun _ => String.toList_ofList, List.map_id]
  decide +kernel

/-! ## The tokens and the items -/

/-- Raw formation of the fence forms the tokens of its items. -/
theorem fence_forms : formsTo 0 fenceBytes (CTree.ctoksList fenceItems) = true := by decide +kernel

/-- A token's judgment reads its shape and its characters only. -/
private theorem tokGood_spelled (terms : List Terminal) (words : List String) (t : CTok) :
    tokGood terms words t = tokGood terms words ⟨t.shape, t.chars, 0, 0⟩ := by
  have hs : satC words t = satC words ⟨t.shape, t.chars, 0, 0⟩ := by
    funext x
    cases x <;> rfl
  unfold tokGood
  rw [hs]
  rfl

private theorem spellings_good :
    (fenceSpellings.all fun s => tokGood termsLit wordsLit ⟨s.1, s.2, 0, 0⟩) = true := by decide +kernel

private theorem tokens_spelled :
    ((CTree.ctoksList fenceItems).all fun t => fenceSpellings.contains (t.shape, t.chars)) = true := by
  decide +kernel

/-- Each token of the fence is shaped, satisfies a terminal predicate and is
legal in value. -/
theorem fence_tokens : ∀ t ∈ CTree.ctoksList fenceItems, tokGood termsLit wordsLit t = true := by
  intro t ht
  rw [tokGood_spelled]
  exact List.all_eq_true.mp spellings_good (t.shape, t.chars)
    (List.contains_iff_mem.mp (List.all_eq_true.mp tokens_spelled t ht))

private theorem front_derives :
    ∀ c ∈ fenceFront, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

private theorem back_derives :
    ∀ c ∈ fenceBack, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

/-- Each item of the fence is a derivation of `item`. -/
theorem fence_derives :
    ∀ c ∈ fenceItems, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact front_derives c h
  · exact back_derives c h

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
