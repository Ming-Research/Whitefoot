module

public meta import Whitefoot.ThirdCase
public import Whitefoot.ThirdCaseStatements
public import Whitefoot.SyntaxProof.Compose
public import Whitefoot.SyntaxProof.LiteralRecord

@[expose] public section

namespace Kernel.HeapCase

private def words : List Bytes := [bytesOf "alias", bytesOf "fn"]

/-- Two aliases, then total and main. The first item always starts a segment. -/
private def cuts : List Bool → List Nat
  | [a, f] => [0] ++ (if a then [1] else []) ++ (if f then [2, 3] else []) ++ [4]
  | _ => []

private def ranges : List (Nat × Nat) :=
  ((startChoices words.length).flatMap fun c => adjacent (cuts c)).eraseDups

private def offsets : List Nat :=
  nats% ((segsBy words [true, true] thirdCaseBytes).map Prod.fst ++ [thirdCaseBytes.length])

set_option maxHeartbeats 4000000 in
private theorem facts : LitFacts thirdCaseBytes thirdCaseItems words offsets ranges cuts := by
  constructor <;> decide +kernel

theorem parses : ThirdCaseParses :=
  ⟨_, literal_derives recognitionExact grammarUnambiguous facts⟩

theorem records : ThirdCaseRecords := by
  unfold ThirdCaseRecords
  exact ⟨by decide +kernel, by decide +kernel, by rfl⟩

end Kernel.HeapCase
