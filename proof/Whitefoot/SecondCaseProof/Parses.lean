module

public meta import Whitefoot.SecondCase
public import Whitefoot.SecondCaseStatements
public import Whitefoot.SyntaxProof.Compose
public import Whitefoot.SyntaxProof.LiteralRecord

/-!
# Parsing the second program with and without the requirement

Both records have two aliases followed by three functions. Removing the
contract changes the byte offsets but leaves the item boundaries in the
same order. The kernel checks each record's literal items and all choices
of diagnostic segments against its own bytes [GRAM-1, GRAM-2].
-/

@[expose] public section


namespace Kernel

def secondWords : List Bytes := [bytesOf "alias", bytesOf "fn"]

/-- Item boundaries for each choice of segment starters. The first alias
starts the record even when aliases do not start segments. -/
def secondCut : List Bool → List Nat
  | [a, f] => [0] ++ (if a then [1] else []) ++ (if f then [2, 3, 4] else []) ++ [5]
  | _ => []

def secondRanges : List (Nat × Nat) :=
  ((startChoices secondWords.length).flatMap fun c => adjacent (secondCut c)).eraseDups

/-- With both words selected, each item occupies one segment. The offsets
are witnesses for the range and cut checks in `LitFacts`. -/
def itemOffsets (bs : Bytes) : List Nat :=
  (segsBy secondWords [true, true] bs).map Prod.fst ++ [bs.length]

def secondOffs : List Nat := nats% itemOffsets secondCaseBytes
def unboundBytes : Bytes := nats% linesBytes secondCaseUnboundLines
def unboundOffs : List Nat := nats% itemOffsets unboundBytes

private theorem unboundBytes_lines : unboundBytes = linesBytes secondCaseUnboundLines := by
  decide +kernel

def atStart (t : CTok) : CTok := { t with start := 0, stop := 0 }

/-- The token check reads no position. -/
private theorem tokGood_atStart (t : CTok) :
    tokGood termsLit wordsLit (atStart t) = tokGood termsLit wordsLit t := by
  have same : satC wordsLit (atStart t) = satC wordsLit t := funext fun x => by cases x <;> rfl
  unfold tokGood
  rw [same]
  rfl

/-- A record repeats most of its tokens' texts, so each is checked once. -/
private theorem tokensGood_of_texts {ts : List CTok}
    (h : ∀ u ∈ (ts.map atStart).eraseDups, tokGood termsLit wordsLit u = true) :
    ∀ t ∈ ts, tokGood termsLit wordsLit t = true := fun t ht =>
  tokGood_atStart t ▸ h _ (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))

set_option maxHeartbeats 4000000 in
private theorem secondFacts :
    LitFacts secondCaseBytes secondCaseItems secondWords secondOffs secondRanges secondCut := by
  constructor
  case tokensGood => exact tokensGood_of_texts (by decide +kernel)
  all_goals decide +kernel

set_option maxHeartbeats 4000000 in
private theorem unboundFacts :
    LitFacts unboundBytes secondCaseUnboundItems secondWords unboundOffs secondRanges secondCut := by
  constructor
  case tokensGood => exact tokensGood_of_texts (by decide +kernel)
  all_goals decide +kernel

/-- The original bytes derive the tree used by all three readings. -/
theorem secondCaseParses : SecondCaseParses :=
  ⟨_, literal_derives recognitionExact grammarUnambiguous secondFacts⟩

/-- The source lines without the contract derive the control's own tree. -/
theorem secondCaseUnboundParses :
    ∃ toks, judgeRecord .source (linesBytes secondCaseUnboundLines) = .derived secondCaseUnboundTree toks := by
  rw [← unboundBytes_lines]
  exact ⟨_, literal_derives recognitionExact grammarUnambiguous unboundFacts⟩

end Kernel
