import Whitefoot.SyntaxProof.LiteralRecord
import Whitefoot.Prelude.ReadData

/-!
# The function fence's tokens are legal

The kernel judges each spelling of the fence once and finds the spelling of
each token among them.
-/

namespace Kernel.Prelude

set_option maxRecDepth 100000
set_option maxHeartbeats 0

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

theorem trialBroken (n : Nat) : n = n + 1 := by
  rfl

def trialMissing : Nat := missingName

end Kernel.Prelude
