module

public import Whitefoot.SyntaxProof.WorkedChars

/-!
# The worked example's diagnostic segments form

The worked example's segment data as a literal record's (`WorkedChars.lean`,
"A literal record's diagnostic segments"): its lines begin with no lower
word, `alias`, `enum` or `fn`, and the six lines that begin with one of them
cut it into six chunks, one item to each. The kernel checks the lower words
its lines begin with, raw formation of each range of chunks any choice of
segment starts gives, and, for each choice, that its segments are runs of
chunks whose tokens are the record's (`LiteralRecord.lean`, `LitFacts`).
-/

@[expose] public section


namespace Kernel

/-- The lower words the worked example's lines begin with: `alias`, `enum`
and `fn`. -/
def exWords : List Bytes := [[97, 108, 105, 97, 115], [101, 110, 117, 109], [102, 110]]

/-- The worked example's chunk boundaries: its start, the six lines that
begin with one of `exWords`, and its end. -/
def exOffs : List Nat := [0, 45, 93, 136, 407, 712, 1148]

/-- Every pair of chunk boundaries that delimits a segment for some choice. -/
def exRanges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 6), (1, 2), (1, 3), (1, 6), (2, 3), (2, 6), (3, 4), (4, 5), (5, 6)]

/-- The chunk boundaries of the segments when `alias`, `enum` and `fn` each
start a segment or not. -/
def exCut : List Bool → List Nat
  | [a, e, f] => [0] ++ (if a then [1] else []) ++ (if e then [2] else []) ++ (if f then [3, 4, 5] else []) ++ [6]
  | _ => []

/-- The worked example is not empty. -/
theorem exBytes_nonempty : exBytes.isEmpty = false := rfl

/-- Each of `exWords` is the lower word its bytes begin with. -/
theorem exWords_own : ∀ w ∈ exWords, lowerBytesAt w = some w := by decide +kernel

/-- Each line of the worked example begins with no lower word, `alias`,
`enum` or `fn`. -/
theorem exLines_known : ∀ x ∈ lineStarts 0 true exBytes, knownWords exWords x.2 = true := by
  decide +kernel

/-- Raw formation of each range of chunks any choice gives forms the tokens
of its items. -/
theorem exRanges_form : ∀ p ∈ exRanges,
    formsTo (offAt exOffs p.1) (sliceOf exBytes (offAt exOffs p.1) (offAt exOffs p.2))
      (CTree.ctoksList (runOf exItems p.1 p.2)) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- For each choice of the words that start a segment: the segments are the
chunk runs of `exCut`, each among `exRanges`, and their items' tokens are
the record's. -/
theorem exCuts_hold : ∀ c ∈ startChoices exWords.length,
    segsBy exWords c exBytes = (adjacent (exCut c)).map (fun p => (offAt exOffs p.1, offAt exOffs p.2)) ∧
    (∀ p ∈ adjacent (exCut c), p ∈ exRanges) ∧
    (adjacent (exCut c)).flatMap (fun p => CTree.ctoksList (runOf exItems p.1 p.2)) = CTree.ctoksList exItems := by
  decide +kernel

end Kernel
