import Whitefoot.SyntaxProof.Compose
import Whitefoot.SyntaxProof.LiteralRecord
import Whitefoot.OverlapCaseProof.Judged

/-!
# The first overlap case parses, is accepted, and has its one site

Proves the statements of acceptance and of the sites of
`OverlapCase.lean` by the first concurrent case's route
(`FirstCaseProof/Parses.lean`): the case and its two controls are literal
records whose facts the kernel checks (`Judged.lean`), so each derives its
literal tree given `RecognitionExact` and `GrammarUnambiguous`
(`SyntaxProof/LiteralRecord.lean`), which part L2 proves
(`SyntaxProof/Compose.lean`). The controls' theorems speak of the bytes of
their lines, so that the sites the judgment refuses them are those of the
trees their source lines derive. The sites and the permission are the
kernel's evaluation of the judgment of [PAR-1] (`Judged.lean`).
-/

namespace Kernel

/-- What the kernel checks of the case as a literal record. -/
theorem overlapCaseFacts : LitFacts overlapCaseBytes overlapCaseItems fnWords overlapCaseOffs fnRanges fnCut :=
  ⟨overlapCaseBytes_nonempty, fnWords_own, overlapCaseLines_known, overlapCase_tokGood, overlapCase_items_derive,
    overlapCaseRanges_form, overlapCaseCuts_hold⟩

/-- The case's bytes derive one tree, `overlapCaseTree`. -/
theorem overlapCaseParses : OverlapCaseParses := by
  unfold OverlapCaseParses
  exact ⟨_, literal_derives recognitionExact grammarUnambiguous overlapCaseFacts⟩

/-- The case parses, meets GIVE-1, and chapter 12's judgments give it no
rejection. -/
theorem overlapCaseAccepted : OverlapCaseAccepted := by
  unfold OverlapCaseAccepted
  exact ⟨overlapCaseParses, overlapCase_give, overlapCase_views_pass⟩

/-- What the kernel checks of the first control as a literal record. -/
theorem sameBindingFacts : LitFacts sameBindingBytes sameBindingItems fnWords sameBindingOffs fnRanges fnCut :=
  ⟨sameBindingBytes_nonempty, fnWords_own, sameBindingLines_known, sameBinding_tokGood, sameBinding_items_derive,
    sameBindingRanges_form, sameBindingCuts_hold⟩

/-- The first control's lines derive the tree whose source
`sameBindingSource` reads. -/
theorem sameBindingParses :
    ∃ toks, judgeRecord .source (linesBytes sameBindingLines) =
      .derived (.node "program" (CTree.toTreeList sameBindingItems)) toks := by
  rw [← sameBindingBytes_lines]
  exact ⟨_, literal_derives recognitionExact grammarUnambiguous sameBindingFacts⟩

/-- What the kernel checks of the second control as a literal record. -/
theorem operandReadFacts : LitFacts operandReadBytes operandReadItems fnWords operandReadOffs fnRanges fnCut :=
  ⟨operandReadBytes_nonempty, fnWords_own, operandReadLines_known, operandRead_tokGood, operandRead_items_derive,
    operandReadRanges_form, operandReadCuts_hold⟩

/-- The second control's lines derive the tree whose source
`operandReadSource` reads. -/
theorem operandReadParses :
    ∃ toks, judgeRecord .source (linesBytes operandReadLines) =
      .derived (.node "program" (CTree.toTreeList operandReadItems)) toks := by
  rw [← operandReadBytes_lines]
  exact ⟨_, literal_derives recognitionExact grammarUnambiguous operandReadFacts⟩

/-- The sites the judgment of [PAR-1] derives for the case are exactly the run
of its two `let` statements and that of its two calls. -/
theorem overlapCaseSites_derived : OverlapCaseSites := overlapCase_sites

/-- The judgment derives no site of the calls of the control whose two calls write one
binding. -/
theorem overlapCaseSameBindingRefused : OverlapCaseSameBindingRefused := sameBinding_sites

/-- The judgment derives no site of the calls of the control whose later call's value
argument reads the binding the earlier call writes. -/
theorem overlapCaseOperandReadRefused : OverlapCaseOperandReadRefused := operandRead_sites

/-- The judgment of [PAR-1] permits the run of the case's two calls. -/
theorem overlapCasePermitted : OverlapCasePermitted := by
  unfold OverlapCasePermitted
  have h := overlapCase_run_permitted
  unfold sitePermitted at h
  revert h
  cases hm : SourceSite.members overlapCaseParams overlapCaseSource { fn := "main", first := [2], count := 2 } with
  | none => intro h; exact absurd h Bool.false_ne_true
  | some ms =>
    intro h
    have permits : ((SiteView.run (ms.map (·.1))).permits (judgesOf overlapCaseParams overlapCaseSource ms) &&
        SourceSite.certificatesHold overlapCaseParams overlapCaseSource { fn := "main", first := [2], count := 2 }) =
          true := ((Bool.and_eq_true _ _).mp h).2
    exact ⟨ms, rfl, ((Bool.and_eq_true _ _).mp permits).1⟩

end Kernel
