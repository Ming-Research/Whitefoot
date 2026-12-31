module

public import Whitefoot.FirstCaseProof.Segments

/-!
# The refused case as a literal record

The kernel's checks of the case WAIT-3 refuses,
`tests/conformance/cases/wait3-neg-callee-does-not-wait.wf`, as a literal
record (`SyntaxProof/LiteralRecord.lean`, `LitFacts`), so that its refusal
(`FirstCaseProbe.lean`, `refusedCase_views_reject`) is of the tree its bytes
derive: its tokens, its items, and its segments, whose words, ranges and
cuts are the first case's (`Segments.lean`).
-/

@[expose] public section


namespace Kernel

/-- The refused case's chunk boundaries: its start, the line of `fn main`,
and its end. -/
def refusedCaseOffs : List Nat := [0, 62, 215]

/-- Every token of the refused case is shaped, satisfies a terminal
predicate and is legal in value. -/
theorem refusedCase_tokGood : ∀ t ∈ CTree.ctoksList refusedCaseItems, tokGood termsLit wordsLit t = true := by
  decide +kernel

/-- Each item of the refused case's tree is a derivation of `item`. -/
theorem refusedCase_items_derive :
    ∀ c ∈ refusedCaseItems, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

/-- The refused case is not empty. -/
theorem refusedCaseBytes_nonempty : refusedCaseBytes.isEmpty = false := rfl

/-- Each line of the refused case begins with no lower word or with `fn`. -/
theorem refusedCaseLines_known : ∀ x ∈ lineStarts 0 true refusedCaseBytes, knownWords fnWords x.2 = true := by
  decide +kernel

/-- Raw formation of each range of chunks either choice gives forms the
tokens of its items. -/
theorem refusedCaseRanges_form : ∀ p ∈ fnRanges,
    formsTo (offAt refusedCaseOffs p.1) (sliceOf refusedCaseBytes (offAt refusedCaseOffs p.1) (offAt refusedCaseOffs p.2))
      (CTree.ctoksList (runOf refusedCaseItems p.1 p.2)) = true := by
  decide +kernel

/-- For each choice of whether `fn` starts a segment: the segments are the
chunk runs of `fnCut`, each among `fnRanges`, and their items' tokens are
the record's. -/
theorem refusedCaseCuts_hold : ∀ c ∈ startChoices fnWords.length,
    segsBy fnWords c refusedCaseBytes =
      (adjacent (fnCut c)).map (fun p => (offAt refusedCaseOffs p.1, offAt refusedCaseOffs p.2)) ∧
    (∀ p ∈ adjacent (fnCut c), p ∈ fnRanges) ∧
    (adjacent (fnCut c)).flatMap (fun p => CTree.ctoksList (runOf refusedCaseItems p.1 p.2)) =
      CTree.ctoksList refusedCaseItems := by
  decide +kernel

end Kernel
