import Whitefoot.SyntaxProof.Shared
import Whitefoot.SyntaxProof.WorkedFacts
import Whitefoot.SyntaxProof.WorkedTables
import Whitefoot.SyntaxProof.WorkedTokens

/-!
# The worked example's tokens are shaped, satisfy a terminal and are legal

The kernel's check of the example's tokens (`WorkedTokens.lean`), read with
the model's tables and its `Tok.shaped`.
-/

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

/-- Every token of the example is shaped, satisfies a terminal predicate and
is legal in value. -/
theorem good_tok (t : CTok) (ht : t ∈ CTree.ctoksList exItems) :
    t.tok.shaped = true ∧ (tokSats t.tok).isEmpty = false ∧ valueLegal t.tok = true := by
  have h := exItems_tokGood t ht
  simp only [tokGood, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by rw [shaped_tok]; exact h1, ?_, by rw [valueLegal_tok]; exact h3⟩
  rw [tokSats_eq, grammarTerms_eq, sat_fun]
  show (tokSatsBy termsLit (satC wordsLit t) (String.ofList t.chars)).isEmpty = false
  simpa using h2

end Kernel
