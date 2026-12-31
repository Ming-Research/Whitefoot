module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.OverlapCase
public import Whitefoot.FirstCaseProof.Segments

/-!
# What the kernel decides of the first overlap case and its controls

The kernel's own evaluation, with no native code, of the judgments the
first overlap case's statements of acceptance and permission
(`OverlapCase.lean`) read: that each of the three byte literals is the bytes
of its lines; the checks of the case and of its two controls as literal
records (`SyntaxProof/LiteralRecord.lean`, `LitFacts`), whose segment words,
ranges and cuts are the first concurrent case's (`FirstCaseProof/Segments.lean`):
two lines begin with `fn`, the first at the start; GIVE-1 and chapter 12's
views of the case; the sites the judgment of [PAR-1] derives for the case
and for each control; and the permission of the run of the case's two
calls. `Parses.lean` and `Choice.lean` prove the statements from these.
-/

@[expose] public section


namespace Kernel

/-! ## The bytes are the lines' -/

/-- The case's byte literal is the bytes of its lines. -/
theorem overlapCaseBytes_lines : overlapCaseBytes = linesBytes overlapCaseLines := by decide +kernel

/-- The first control's byte literal is the bytes of its lines. -/
theorem sameBindingBytes_lines : sameBindingBytes = linesBytes sameBindingLines := by decide +kernel

/-- The second control's byte literal is the bytes of its lines. -/
theorem operandReadBytes_lines : operandReadBytes = linesBytes operandReadLines := by decide +kernel

/-! ## The case as a literal record -/

/-- The case's chunk boundaries: its start, the line of `fn main`, and its
end. -/
def overlapCaseOffs : List Nat := [0, 103, 424]

/-- The case is not empty. -/
theorem overlapCaseBytes_nonempty : overlapCaseBytes.isEmpty = false := rfl

/-- Each line of the case begins with no lower word or with `fn`. -/
theorem overlapCaseLines_known : ∀ x ∈ lineStarts 0 true overlapCaseBytes, knownWords fnWords x.2 = true := by
  decide +kernel

/-- Every token of the case is shaped, satisfies a terminal predicate and
is legal in value. -/
theorem overlapCase_tokGood : ∀ t ∈ CTree.ctoksList overlapCaseItems, tokGood termsLit wordsLit t = true := by
  decide +kernel

/-- Each item of the case's tree is a derivation of `item`. -/
theorem overlapCase_items_derive :
    ∀ c ∈ overlapCaseItems, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

/-- Raw formation of each range of chunks either choice gives forms the
tokens of its items. -/
theorem overlapCaseRanges_form : ∀ p ∈ fnRanges,
    formsTo (offAt overlapCaseOffs p.1) (sliceOf overlapCaseBytes (offAt overlapCaseOffs p.1) (offAt overlapCaseOffs p.2))
      (CTree.ctoksList (runOf overlapCaseItems p.1 p.2)) = true := by
  decide +kernel

/-- For each choice of whether `fn` starts a segment: the segments are the
chunk runs of `fnCut`, each among `fnRanges`, and their items' tokens are
the record's. -/
theorem overlapCaseCuts_hold : ∀ c ∈ startChoices fnWords.length,
    segsBy fnWords c overlapCaseBytes =
      (adjacent (fnCut c)).map (fun p => (offAt overlapCaseOffs p.1, offAt overlapCaseOffs p.2)) ∧
    (∀ p ∈ adjacent (fnCut c), p ∈ fnRanges) ∧
    (adjacent (fnCut c)).flatMap (fun p => CTree.ctoksList (runOf overlapCaseItems p.1 p.2)) =
      CTree.ctoksList overlapCaseItems := by
  decide +kernel

/-! ## The first control as a literal record -/

/-- The first control's chunk boundaries: its start, the line of `fn main`,
and its end. -/
def sameBindingOffs : List Nat := [0, 103, 423]

/-- The first control is not empty. -/
theorem sameBindingBytes_nonempty : sameBindingBytes.isEmpty = false := rfl

/-- Each line of the first control begins with no lower word or with `fn`. -/
theorem sameBindingLines_known : ∀ x ∈ lineStarts 0 true sameBindingBytes, knownWords fnWords x.2 = true := by
  decide +kernel

/-- Every token of the first control is shaped, satisfies a terminal
predicate and is legal in value. -/
theorem sameBinding_tokGood : ∀ t ∈ CTree.ctoksList sameBindingItems, tokGood termsLit wordsLit t = true := by
  decide +kernel

/-- Each item of the first control's tree is a derivation of `item`. -/
theorem sameBinding_items_derive :
    ∀ c ∈ sameBindingItems, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

/-- Raw formation of each range of chunks either choice gives forms the
tokens of its items. -/
theorem sameBindingRanges_form : ∀ p ∈ fnRanges,
    formsTo (offAt sameBindingOffs p.1) (sliceOf sameBindingBytes (offAt sameBindingOffs p.1) (offAt sameBindingOffs p.2))
      (CTree.ctoksList (runOf sameBindingItems p.1 p.2)) = true := by
  decide +kernel

/-- For each choice of whether `fn` starts a segment, the first control's
segments are the chunk runs of `fnCut` and carry its tokens. -/
theorem sameBindingCuts_hold : ∀ c ∈ startChoices fnWords.length,
    segsBy fnWords c sameBindingBytes =
      (adjacent (fnCut c)).map (fun p => (offAt sameBindingOffs p.1, offAt sameBindingOffs p.2)) ∧
    (∀ p ∈ adjacent (fnCut c), p ∈ fnRanges) ∧
    (adjacent (fnCut c)).flatMap (fun p => CTree.ctoksList (runOf sameBindingItems p.1 p.2)) =
      CTree.ctoksList sameBindingItems := by
  decide +kernel

/-! ## The second control as a literal record -/

/-- The second control's chunk boundaries: its start, the line of `fn main`,
and its end. -/
def operandReadOffs : List Nat := [0, 103, 424]

/-- The second control is not empty. -/
theorem operandReadBytes_nonempty : operandReadBytes.isEmpty = false := rfl

/-- Each line of the second control begins with no lower word or with `fn`. -/
theorem operandReadLines_known : ∀ x ∈ lineStarts 0 true operandReadBytes, knownWords fnWords x.2 = true := by
  decide +kernel

/-- Every token of the second control is shaped, satisfies a terminal
predicate and is legal in value. -/
theorem operandRead_tokGood : ∀ t ∈ CTree.ctoksList operandReadItems, tokGood termsLit wordsLit t = true := by
  decide +kernel

/-- Each item of the second control's tree is a derivation of `item`. -/
theorem operandRead_items_derive :
    ∀ c ∈ operandReadItems, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

/-- Raw formation of each range of chunks either choice gives forms the
tokens of its items. -/
theorem operandReadRanges_form : ∀ p ∈ fnRanges,
    formsTo (offAt operandReadOffs p.1) (sliceOf operandReadBytes (offAt operandReadOffs p.1) (offAt operandReadOffs p.2))
      (CTree.ctoksList (runOf operandReadItems p.1 p.2)) = true := by
  decide +kernel

/-- For each choice of whether `fn` starts a segment, the second control's
segments are the chunk runs of `fnCut` and carry its tokens. -/
theorem operandReadCuts_hold : ∀ c ∈ startChoices fnWords.length,
    segsBy fnWords c operandReadBytes =
      (adjacent (fnCut c)).map (fun p => (offAt operandReadOffs p.1, offAt operandReadOffs p.2)) ∧
    (∀ p ∈ adjacent (fnCut c), p ∈ fnRanges) ∧
    (adjacent (fnCut c)).flatMap (fun p => CTree.ctoksList (runOf operandReadItems p.1 p.2)) =
      CTree.ctoksList operandReadItems := by
  decide +kernel

/-! ## The judgments -/

/-- The case's tree meets GIVE-1. -/
theorem overlapCase_give : giveFailures overlapCaseTree = [] := by decide +kernel

/-- Chapter 12's judgments give the case no rejection. -/
theorem overlapCase_views_pass :
    sourceRejections overlapCaseParams overlapCaseSource firstCaseTyping = [] := by
  decide +kernel

/-- The judgment of [PAR-1] derives for the case the run of its two `let`
statements and that of its two calls. -/
theorem overlapCase_sites : sitesOf overlapCaseParams overlapCaseSource = overlapCaseLets :: overlapCaseSites := by
  decide +kernel

/-- The judgment derives no site of the first control's calls. -/
theorem sameBinding_sites : sitesOf overlapCaseParams sameBindingSource = [overlapCaseLets] := by
  decide +kernel

/-- The judgment derives no site of the second control's calls. -/
theorem operandRead_sites : sitesOf overlapCaseParams operandReadSource = [overlapCaseLets] := by
  decide +kernel

/-- The judgment permits the run of the case's two calls. -/
theorem overlapCase_run_permitted :
    sitePermitted overlapCaseParams overlapCaseSource { fn := "main", first := [2], count := 2 } = true := by
  decide +kernel

/-- The view of the case's code at its one site, under the judges of its
code, is permitted. -/
theorem overlapCase_root_view_permits :
    (overlapCaseCode.views [] 0).permits overlapCaseCode.judges = true := by
  decide +kernel

end Kernel
