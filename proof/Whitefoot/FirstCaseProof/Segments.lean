module

public import Whitefoot.FirstCase
public import Whitefoot.SyntaxProof.WorkedChars

/-!
# The first case's diagnostic segments form

The first case's segment data as a literal record's
(`SyntaxProof/WorkedChars.lean`, "A literal record's diagnostic segments"):
its lines begin with no lower word or with `fn`, and its two lines that
begin with `fn` cut it into two chunks, one function to each. The kernel
checks the lower words its lines begin with, raw formation of each range of
chunks either choice of whether `fn` starts a segment gives, and, for each
choice, that its segments are runs of chunks whose tokens are the record's
(`SyntaxProof/LiteralRecord.lean`, `LitFacts`). The refused case
(`Refused.lean`) has the same words, ranges and cuts.
-/

@[expose] public section


namespace Kernel

/-- The one lower word the lines of both programs of the first case begin
with: `fn`. -/
def fnWords : List Bytes := [[102, 110]]

/-- The chunk ranges of a record with two lines that begin with `fn`, the
first at its start: each function alone, or both. -/
def fnRanges : List (Nat × Nat) := [(0, 1), (1, 2), (0, 2)]

/-- The chunk boundaries of the segments of such a record when `fn` starts a
segment or not. -/
def fnCut : List Bool → List Nat
  | [true] => [0, 1, 2]
  | _ => [0, 2]

/-- The first case's chunk boundaries: its start, the line of `fn main`, and
its end. -/
def firstCaseOffs : List Nat := [0, 224, 701]

/-- The first case is not empty. -/
theorem firstCaseBytes_nonempty : firstCaseBytes.isEmpty = false := rfl

/-- `fn` is the lower word its bytes begin with. -/
theorem fnWords_own : ∀ w ∈ fnWords, lowerBytesAt w = some w := by decide +kernel

/-- Each line of the first case begins with no lower word or with `fn`. -/
theorem firstCaseLines_known : ∀ x ∈ lineStarts 0 true firstCaseBytes, knownWords fnWords x.2 = true := by
  decide +kernel

/-- Raw formation of each range of chunks either choice gives forms the
tokens of its items. -/
theorem firstCaseRanges_form : ∀ p ∈ fnRanges,
    formsTo (offAt firstCaseOffs p.1) (sliceOf firstCaseBytes (offAt firstCaseOffs p.1) (offAt firstCaseOffs p.2))
      (CTree.ctoksList (runOf firstCaseItems p.1 p.2)) = true := by
  decide +kernel

/-- For each choice of whether `fn` starts a segment: the segments are the
chunk runs of `fnCut`, each among `fnRanges`, and their items' tokens are
the record's. -/
theorem firstCaseCuts_hold : ∀ c ∈ startChoices fnWords.length,
    segsBy fnWords c firstCaseBytes =
      (adjacent (fnCut c)).map (fun p => (offAt firstCaseOffs p.1, offAt firstCaseOffs p.2)) ∧
    (∀ p ∈ adjacent (fnCut c), p ∈ fnRanges) ∧
    (adjacent (fnCut c)).flatMap (fun p => CTree.ctoksList (runOf firstCaseItems p.1 p.2)) =
      CTree.ctoksList firstCaseItems := by
  decide +kernel

end Kernel
