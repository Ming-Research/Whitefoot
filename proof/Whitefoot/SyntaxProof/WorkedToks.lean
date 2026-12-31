module

public import Whitefoot.SyntaxProof.Shared
public import Whitefoot.SyntaxProof.WorkedFacts
public import Whitefoot.SyntaxProof.WorkedTables

/-!
# A literal record's token checks read with the model's tables

The kernel checks a literal record's tokens with the literal tables
(`WorkedTables.lean`) and `shapedC`; these lemmas read such a check with the
model's tables and its `Tok.shaped` (`LiteralRecord.lean`, `good_tok`).
-/

@[expose] public section


namespace Kernel

/-- `satC` with the literal reserved words is `satisfies`. -/
theorem sat_fun (t : CTok) : satisfies t.tok = satC wordsLit t := by
  funext x
  rw [satisfies_tok, reservedWords_eq]

/-- `Tok.shaped` is `shapedOf` of the token's own shape, text and bytes. -/
theorem shaped_eq (u : Tok) : u.shaped = shapedOf u.shape u.text (bytesOf u.text) := by
  unfold Tok.shaped shapedOf
  cases formSegment 0 (bytesOf u.text) with
  | error e => rfl
  | ok l => rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

/-- `shapedC` is `Tok.shaped`. -/
theorem shaped_tok (t : CTok) : t.tok.shaped = shapedC t := by
  rw [shapedC_eq]
  exact shaped_eq t.tok

end Kernel
