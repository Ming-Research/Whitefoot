import Whitefoot.SecondCaseStatements
import Whitefoot.SyntaxProof.Compose
import Whitefoot.SyntaxProof.LiteralRecord

/-!
# Parsing the second program with and without the requirement

Both records have two aliases followed by three functions. Removing the
contract changes the byte offsets but leaves the item boundaries in the
same order. The kernel checks each record's literal items and all choices
of diagnostic segments against its own bytes [GRAM-1, GRAM-2].
-/

namespace Kernel

private def secondWords : List Bytes := [bytesOf "alias", bytesOf "fn"]

/-- Item boundaries for each choice of segment starters. The first alias
starts the record even when aliases do not start segments. -/
private def secondCut : List Bool → List Nat
  | [a, f] => [0] ++ (if a then [1] else []) ++ (if f then [2, 3, 4] else []) ++ [5]
  | _ => []

private def secondRanges : List (Nat × Nat) :=
  ((startChoices secondWords.length).flatMap fun c => adjacent (secondCut c)).eraseDups

/-- With both words selected, each item occupies one segment. The offsets
are witnesses for the range and cut checks in `LitFacts`. -/
private def itemOffsets (bs : Bytes) : List Nat :=
  (segsBy secondWords [true, true] bs).map Prod.fst ++ [bs.length]

private def secondOffs : List Nat := nats% itemOffsets secondCaseBytes
private def unboundBytes : Bytes := nats% linesBytes secondCaseUnboundLines
private def unboundOffs : List Nat := nats% itemOffsets unboundBytes

private theorem unboundBytes_lines : unboundBytes = linesBytes secondCaseUnboundLines := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem secondFacts :
    LitFacts secondCaseBytes secondCaseItems secondWords secondOffs secondRanges secondCut := by
  constructor <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem unboundFacts :
    LitFacts unboundBytes secondCaseUnboundItems secondWords unboundOffs secondRanges secondCut := by
  constructor <;> decide +kernel

/-- The original bytes derive the tree used by all three readings. -/
theorem secondCaseParses : SecondCaseParses :=
  ⟨_, literal_derives recognitionExact grammarUnambiguous secondFacts⟩

/-- The source lines without the contract derive the control's own tree. -/
theorem secondCaseUnboundParses :
    ∃ toks, judgeRecord .source (linesBytes secondCaseUnboundLines) = .derived secondCaseUnboundTree toks := by
  rw [← unboundBytes_lines]
  exact ⟨_, literal_derives recognitionExact grammarUnambiguous unboundFacts⟩

end Kernel
