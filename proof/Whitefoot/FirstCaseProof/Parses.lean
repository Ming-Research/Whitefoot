module

public import Whitefoot.SyntaxProof.Compose
public import Whitefoot.SyntaxProof.LiteralRecord
public import Whitefoot.FirstCaseProbe
public import Whitefoot.FirstCaseProof.Tokens
public import Whitefoot.FirstCaseProof.Items
public import Whitefoot.FirstCaseProof.Segments
public import Whitefoot.FirstCaseProof.Give
public import Whitefoot.FirstCaseProof.Refused

/-!
# The first case parses and is accepted

Proves `FirstCaseParses` and `FirstCaseAccepted` (`FirstCase.lean`) by the
worked example's route: the first case is a literal record whose tokens,
items and segments the kernel checks (`Tokens.lean`, `Items.lean`,
`Segments.lean`), so it derives its literal tree given `RecognitionExact`
and `GrammarUnambiguous` (`SyntaxProof/LiteralRecord.lean`), which part L2
proves (`SyntaxProof/Compose.lean`). Its tree meets GIVE-1 (`Give.lean`)
and chapter 12's judgments give it no rejection (`FirstCaseProbe.lean`).
The case WAIT-3 refuses derives its literal tree by the same route
(`Refused.lean`), so that the refusal `refusedCase_views_reject` states is
of the tree its bytes derive.
-/

@[expose] public section


namespace Kernel

/-- What the kernel checks of the first case as a literal record. -/
theorem firstCaseFacts : LitFacts firstCaseBytes firstCaseItems fnWords firstCaseOffs fnRanges fnCut :=
  ⟨firstCaseBytes_nonempty, fnWords_own, firstCaseLines_known, firstCase_tokGood, firstCase_items_derive,
    firstCaseRanges_form, firstCaseCuts_hold⟩

/-- The first case's bytes derive one tree, `firstCaseTree`. -/
theorem firstCaseParses : FirstCaseParses := by
  unfold FirstCaseParses
  exact ⟨_, literal_derives recognitionExact grammarUnambiguous firstCaseFacts⟩

/-- The first case parses, meets GIVE-1, and chapter 12's judgments of the
views read from its tree give no rejection. -/
theorem firstCaseAccepted : FirstCaseAccepted := by
  unfold FirstCaseAccepted
  exact ⟨firstCaseParses, firstCase_give, firstCase_views_pass⟩

/-- What the kernel checks of the refused case as a literal record. -/
theorem refusedCaseFacts : LitFacts refusedCaseBytes refusedCaseItems fnWords refusedCaseOffs fnRanges fnCut :=
  ⟨refusedCaseBytes_nonempty, fnWords_own, refusedCaseLines_known, refusedCase_tokGood, refusedCase_items_derive,
    refusedCaseRanges_form, refusedCaseCuts_hold⟩

/-- The refused case's bytes derive one tree, `refusedCaseTree`, whose views
WAIT-3 refuses (`refusedCase_views_reject`). -/
theorem refusedCaseParses : ∃ toks, judgeRecord .source refusedCaseBytes = .derived refusedCaseTree toks :=
  ⟨_, literal_derives recognitionExact grammarUnambiguous refusedCaseFacts⟩

end Kernel
