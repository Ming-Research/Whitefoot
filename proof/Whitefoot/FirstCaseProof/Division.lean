module

public import Whitefoot.FirstCaseDivision
public import Whitefoot.FirstCaseProof.Segments
public import Whitefoot.SyntaxProof.Compose
public import Whitefoot.SyntaxProof.LiteralRecord

/-!
# The division variants of the first case parse

Proves `GuardedDivisionParses` and `UnguardedDivisionParses`
(`FirstCaseDivision.lean`) by the first case's route
(`FirstCaseProof/Parses.lean`): each variant is a literal record whose
tokens, items and segments the kernel checks, so it derives its literal tree
given `RecognitionExact` and `GrammarUnambiguous`
(`SyntaxProof/LiteralRecord.lean`), which part L2 proves
(`SyntaxProof/Compose.lean`). Each variant's two lines that begin with `fn`
cut it as the first case's do (`Segments.lean`); the variants' lines that
differ from the first case's, the block's assignment and the atomic
statement's guard, come before `fn main`, so its line starts at 233 in the
guarded variant and at 212 in the unguarded one, and the bytes end at 710 and
689.
-/

@[expose] public section


namespace Kernel

/-! ## guarded variant -/

/-- The guarded variant's chunk boundaries: its start, the line of `fn main`, and its
end. -/
def guardedDivisionOffs : List Nat := [0, 233, 710]

/-- The guarded variant is not empty. -/
theorem guardedDivisionBytes_nonempty : guardedDivisionBytes.isEmpty = false := rfl

/-- Each line of the guarded variant begins with no lower word or with `fn`. -/
theorem guardedDivisionLines_known : ∀ x ∈ lineStarts 0 true guardedDivisionBytes, knownWords fnWords x.2 = true := by
  decide +kernel

/-- Every token of the guarded variant is shaped, satisfies a terminal predicate and
is legal in value. -/
theorem guardedDivision_tokGood : ∀ t ∈ CTree.ctoksList guardedDivisionItems, tokGood termsLit wordsLit t = true := by
  decide +kernel

/-- Each item of the guarded variant's tree is a derivation of `item`. -/
theorem guardedDivision_items_derive :
    ∀ c ∈ guardedDivisionItems, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

/-- Raw formation of each range of chunks either choice gives forms the
tokens of its items. -/
theorem guardedDivisionRanges_form : ∀ p ∈ fnRanges,
    formsTo (offAt guardedDivisionOffs p.1) (sliceOf guardedDivisionBytes (offAt guardedDivisionOffs p.1) (offAt guardedDivisionOffs p.2))
      (CTree.ctoksList (runOf guardedDivisionItems p.1 p.2)) = true := by
  decide +kernel

/-- For each choice of whether `fn` starts a segment: the segments are the
chunk runs of `fnCut`, each among `fnRanges`, and their items' tokens are
the record's. -/
theorem guardedDivisionCuts_hold : ∀ c ∈ startChoices fnWords.length,
    segsBy fnWords c guardedDivisionBytes =
      (adjacent (fnCut c)).map (fun p => (offAt guardedDivisionOffs p.1, offAt guardedDivisionOffs p.2)) ∧
    (∀ p ∈ adjacent (fnCut c), p ∈ fnRanges) ∧
    (adjacent (fnCut c)).flatMap (fun p => CTree.ctoksList (runOf guardedDivisionItems p.1 p.2)) =
      CTree.ctoksList guardedDivisionItems := by
  decide +kernel

/-- What the kernel checks of the guarded variant as a literal record. -/
theorem guardedDivisionFacts : LitFacts guardedDivisionBytes guardedDivisionItems fnWords guardedDivisionOffs fnRanges fnCut :=
  ⟨guardedDivisionBytes_nonempty, fnWords_own, guardedDivisionLines_known, guardedDivision_tokGood, guardedDivision_items_derive,
    guardedDivisionRanges_form, guardedDivisionCuts_hold⟩

/-- The guarded variant's bytes derive one tree, `guardedDivisionTree`. -/
theorem guardedDivisionParses : GuardedDivisionParses := by
  unfold GuardedDivisionParses
  exact ⟨_, literal_derives recognitionExact grammarUnambiguous guardedDivisionFacts⟩

/-! ## unguarded variant -/

/-- The unguarded variant's chunk boundaries: its start, the line of `fn main`, and its
end. -/
def unguardedDivisionOffs : List Nat := [0, 212, 689]

/-- The unguarded variant is not empty. -/
theorem unguardedDivisionBytes_nonempty : unguardedDivisionBytes.isEmpty = false := rfl

/-- Each line of the unguarded variant begins with no lower word or with `fn`. -/
theorem unguardedDivisionLines_known : ∀ x ∈ lineStarts 0 true unguardedDivisionBytes, knownWords fnWords x.2 = true := by
  decide +kernel

/-- Every token of the unguarded variant is shaped, satisfies a terminal predicate and
is legal in value. -/
theorem unguardedDivision_tokGood : ∀ t ∈ CTree.ctoksList unguardedDivisionItems, tokGood termsLit wordsLit t = true := by
  decide +kernel

/-- Each item of the unguarded variant's tree is a derivation of `item`. -/
theorem unguardedDivision_items_derive :
    ∀ c ∈ unguardedDivisionItems, (rhsRests (satC wordsLit) 100000 (.ref "item") [c]).any List.isEmpty = true := by
  decide +kernel

/-- Raw formation of each range of chunks either choice gives forms the
tokens of its items. -/
theorem unguardedDivisionRanges_form : ∀ p ∈ fnRanges,
    formsTo (offAt unguardedDivisionOffs p.1) (sliceOf unguardedDivisionBytes (offAt unguardedDivisionOffs p.1) (offAt unguardedDivisionOffs p.2))
      (CTree.ctoksList (runOf unguardedDivisionItems p.1 p.2)) = true := by
  decide +kernel

/-- For each choice of whether `fn` starts a segment: the segments are the
chunk runs of `fnCut`, each among `fnRanges`, and their items' tokens are
the record's. -/
theorem unguardedDivisionCuts_hold : ∀ c ∈ startChoices fnWords.length,
    segsBy fnWords c unguardedDivisionBytes =
      (adjacent (fnCut c)).map (fun p => (offAt unguardedDivisionOffs p.1, offAt unguardedDivisionOffs p.2)) ∧
    (∀ p ∈ adjacent (fnCut c), p ∈ fnRanges) ∧
    (adjacent (fnCut c)).flatMap (fun p => CTree.ctoksList (runOf unguardedDivisionItems p.1 p.2)) =
      CTree.ctoksList unguardedDivisionItems := by
  decide +kernel

/-- What the kernel checks of the unguarded variant as a literal record. -/
theorem unguardedDivisionFacts : LitFacts unguardedDivisionBytes unguardedDivisionItems fnWords unguardedDivisionOffs fnRanges fnCut :=
  ⟨unguardedDivisionBytes_nonempty, fnWords_own, unguardedDivisionLines_known, unguardedDivision_tokGood, unguardedDivision_items_derive,
    unguardedDivisionRanges_form, unguardedDivisionCuts_hold⟩

/-- The unguarded variant's bytes derive one tree, `unguardedDivisionTree`. -/
theorem unguardedDivisionParses : UnguardedDivisionParses := by
  unfold UnguardedDivisionParses
  exact ⟨_, literal_derives recognitionExact grammarUnambiguous unguardedDivisionFacts⟩

end Kernel
