import Whitefoot.OverlapCase
import Whitefoot.FirstCaseProof.Segments

/-!
# What the kernel decides of the first overlap case and its controls

The kernel's own evaluation, with no native code, of the judgments the
first overlap case's statements of acceptance and permission
(`OverlapCase.lean`) read: the checks of the case and of its two controls
as literal records (`SyntaxProof/LiteralRecord.lean`, `LitFacts`), GIVE-1
and chapter 12's views of the case, the sites the judgment of [PAR-1]
derives for the case and for each control, and the permission of the run
of the case's two calls.
-/

namespace Kernel

/-! ## The case as a literal record -/

/-- The case's chunk boundaries: its start, the line of `fn main`, and its
end. -/
def overlapCaseOffs : List Nat := [0, 103, 424]

theorem overlapCaseBytes_nonempty : overlapCaseBytes.isEmpty = false := rfl

theorem overlapCaseLines_known : ∀ x ∈ lineStarts 0 true overlapCaseBytes, knownWords fnWords x.2 = true := by
  decide +kernel

theorem overlapCase_tokGood : ∀ t ∈ CTree.ctoksList overlapCaseItems, tokGood termsLit wordsLit t = true := by
  decide +kernel

theorem overlapCase_items_derive :
    ∀ c ∈ overlapCaseItems, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

theorem overlapCaseRanges_form : ∀ p ∈ fnRanges,
    formsTo (offAt overlapCaseOffs p.1) (sliceOf overlapCaseBytes (offAt overlapCaseOffs p.1) (offAt overlapCaseOffs p.2))
      (CTree.ctoksList (runOf overlapCaseItems p.1 p.2)) = true := by
  decide +kernel

theorem overlapCaseCuts_hold : ∀ c ∈ startChoices fnWords.length,
    segsBy fnWords c overlapCaseBytes =
      (adjacent (fnCut c)).map (fun p => (offAt overlapCaseOffs p.1, offAt overlapCaseOffs p.2)) ∧
    (∀ p ∈ adjacent (fnCut c), p ∈ fnRanges) ∧
    (adjacent (fnCut c)).flatMap (fun p => CTree.ctoksList (runOf overlapCaseItems p.1 p.2)) =
      CTree.ctoksList overlapCaseItems := by
  decide +kernel

/-! ## The judgments -/

theorem overlapCase_give : giveFailures overlapCaseTree = [] := by decide +kernel

theorem overlapCase_views_pass :
    sourceRejections overlapCaseParams overlapCaseSource firstCaseTyping = [] := by
  decide +kernel

theorem overlapCase_sites : sitesOf overlapCaseParams overlapCaseSource = overlapCaseSites := by
  decide +kernel

theorem sameBinding_sites : sitesOf overlapCaseParams sameBindingSource = [] := by
  decide +kernel

theorem operandRead_sites : sitesOf overlapCaseParams operandReadSource = [] := by
  decide +kernel

theorem overlapCase_run_permitted :
    runPermitted overlapCaseParams overlapCaseSource { fn := "main", first := [2], count := 2 } = true := by
  decide +kernel

theorem overlapCase_root_view_permits :
    (overlapCaseCode.views [] 0).permits overlapCaseCode.judges = true := by
  decide +kernel

end Kernel
