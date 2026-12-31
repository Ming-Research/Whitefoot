module

import all Init.Data.String.Defs
public import Whitefoot.SyntaxProof.Compose
public import Whitefoot.Prelude.ReadBytes
public import Whitefoot.Prelude.ReadItems
public import Whitefoot.Prelude.ReadTokens
public import Whitefoot.Prelude.Statements

/-!
# The literal inventory is the reader's result

The fence's bytes form the tokens of its literal items (`ReadBytes.lean`),
each token is legal (`ReadTokens.lean`) and each item is a derivation of
`item` (`ReadItems.lean`), so the recognizer gives those items
(`derive_tree`), and the kernel reads them as the inventory.
-/

@[expose] public section


namespace Kernel.Prelude

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! `parseFence` as its two steps over any lexer and recognizer. Proved of
`formSegment` and `derive` themselves, the kernel's check of `parse_of` took
most of this module's time and memory; of variables it cannot unfold them. -/

def parseWith {α ε ε' : Type} (form : α → Except ε (List Tok))
    (tree : List Tok → Except ε' Tree) (x : α) : Option Tree := do
  let ts ← (form x).toOption
  (tree ts).toOption

private theorem parseWith_eq {α ε ε' : Type} {form : α → Except ε (List Tok)}
    {tree : List Tok → Except ε' Tree} {x : α} {ts : List Tok} {t : Tree}
    (forms : form x = .ok ts) (trees : tree ts = .ok t) : parseWith form tree x = some t := by
  unfold parseWith
  rw [forms]
  simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some, trees]

/-- The three steps of `parseFence`, over any text. Stated of variables, the
proof cannot start evaluating the recognizer on the fence, which exhausts
the memory. -/
private theorem parse_of {lines : List String} {bs : Bytes} {ts : List Tok} {t : Tree}
    (bytes : bytesOf ("\n".intercalate lines) = bs) (forms : formSegment 0 bs = .ok ts)
    (tree : derive "program" ts = .ok t) : parseFence lines = some t :=
  have split : parseFence lines =
      parseWith (formSegment 0) (derive "program") (bytesOf ("\n".intercalate lines)) := rfl
  split.trans (bytes ▸ parseWith_eq (bytes.symm ▸ forms) tree)

/-- The recognizer's tree of the fence is that of its items. -/
theorem fence_parses : parseFence functionLines = some (.node "program" (CTree.toTreeList fenceItems)) :=
  parse_of fence_bytes (formsTo_eq fence_forms)
    (derive_tree recognitionExact grammarUnambiguous fence_tokens fence_derives)

/-! ## The records -/

-- The records have no decidable equality, so the kernel compares the two
-- sides by reduction; the elaborator does not try to.
private theorem items_read : (CTree.toTreeList fenceItems).mapM readFunction = some functions := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_, lhs, _) := (← Lean.instantiateMVars (← goal.getType)).eq? | Lean.throwError "not an equation"
    goal.assign (← Lean.Meta.mkEqRefl lhs)

private theorem names_nodup : (functions.map (·.name)).Nodup := by decide +kernel

/-- Removing the repeats of a list without repeats changes nothing. -/
private theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, xs.Nodup → xs.eraseDups = xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.eraseDups_cons, List.filter_eq_self.mpr fun y hy => ?_, eraseDups_nodup h.2]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    rintro rfl
    exact h.1 hy

private theorem some_function : functions.isEmpty = false := by decide +kernel

private theorem names_once :
    (!functions.isEmpty && (functions.map (·.name)).eraseDups == functions.map (·.name)) = true := by
  rw [eraseDups_nodup names_nodup, some_function, beq_self_eq_true]
  rfl

private theorem blocks_read : ∀ f ∈ functions, f.block.isSome = true := by decide +kernel

/-- The steps of `readFunctions` after the tree, over any text. -/
private theorem read_of {lines : List String} {p : String} {ks : List Tree} {fs : List Function}
    (tree : parseFence lines = some (.node p ks)) (items : ks.mapM readFunction = some fs)
    (names : (!fs.isEmpty && (fs.map (·.name)).eraseDups == fs.map (·.name)) = true) :
    readFunctions lines = some fs := by
  unfold readFunctions
  rw [tree]
  simp only [Option.bind_eq_bind, Option.bind_some, Tree.kids, items, names, guard, ↓reduceIte, Option.pure_def]

/-- The literal inventory is the reader's result on the fence. -/
theorem inventoryAgreement : InventoryAgreement :=
  ⟨read_of fence_parses items_read names_once, names_nodup, blocks_read⟩

end Kernel.Prelude
