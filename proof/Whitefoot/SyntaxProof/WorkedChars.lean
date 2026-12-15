import Whitefoot.SyntaxProof.WorkedData

/-!
# The functions the worked example's kernel checks evaluate

The model's functions read a token's text through `String.toList`, which the
kernel cannot finish on a long text (`WorkedData.lean`), and read the
grammar's terminal predicates and reserved words as constants, which the
kernel evaluates again at each use (`research/investigations/spec-redesign/
LEAN-L2.md`, "What the kernel evaluates"). The functions here are the same
judgments over a token's characters, with the tables passed in; each is
proved equal to the model's in `WorkedFacts.lean` or `WorkedToks.lean`,
where the tables are the model's, and evaluated by the kernel with the
literal tables. With them, the checker of derivation trees whose soundness
`WorkedSound.lean` proves, and the data of the example's diagnostic
segments.
-/

namespace Kernel

/-! ## A token's judgments over its characters -/

/-- `stringItems` over a text's characters. -/
def stringItemsC (cs : List Char) : Option (List TextItem) :=
  let interior := (cs.drop 1).take (cs.length - 2)
  textItems 0x22 (interior.length + 1) interior

/-- Whether a STRING's items are legal, as `valueLegal` judges them. -/
def strLegal : Option (List TextItem) → Bool
  | some items => items.all (·.legal 0x22)
  | none => true

/-- `satisfies` of a token, with the reserved words given and STRING read
from the token's characters. -/
def satC (words : List String) (t : CTok) : Terminal → Bool
  | .ident => t.shape == .lower && !words.contains (String.ofList t.chars)
  | .string => t.shape == .str && (stringItemsC t.chars).isSome
  | x => satisfies t.tok x

/-- `valueLegal` of a token, a STRING's items read from its characters. -/
def valueLegalC (t : CTok) : Bool :=
  if t.shape == .str then strLegal (stringItemsC t.chars) else valueLegal t.tok

/-- Whether raw formation of some bytes gives exactly one token, of a shape
and a text. -/
def shapedOf (sh : Shape) (text : String) (bs : Bytes) : Bool :=
  match formSegment 0 bs with
  | .ok [u] => u.shape == sh && u.text == text
  | _ => false

/-- `Tok.shaped` of a token, its bytes read from its characters. -/
def shapedC (t : CTok) : Bool :=
  shapedOf t.shape (String.ofList t.chars) (t.chars.map Char.toNat)

/-- `externalIndices` with the grammar's terminal predicates given. -/
def externalIndicesWith (terms : List Terminal) : List (Terminal × Nat) :=
  [Terminal.digits, .ident, .typeid, .label, .opname, .literal, .string].filterMap fun x =>
    if terms.contains x then some (x, listIndex x terms) else none

/-- `tokSats` of a token of a text, with the grammar's terminal predicates
and the token's satisfaction of each given. -/
def tokSatsBy (terms : List Terminal) (sat : Terminal → Bool) (text : String) : List Nat :=
  let i := listIndex (Terminal.fixed text) terms
  let fixed := if i < terms.length then [i] else []
  fixed ++ (externalIndicesWith terms).filterMap fun (x, j) => if sat x then some j else none

/-- Whether a token is shaped, satisfies a terminal predicate and is legal
in value, with the tables given. -/
def tokGood (terms : List Terminal) (words : List String) (t : CTok) : Bool :=
  shapedC t && !(tokSatsBy terms (satC words t) (String.ofList t.chars)).isEmpty && valueLegalC t

/-! ## The checker of derivation trees -/

/-- The tails of a list of trees left after a derivation of a right-hand
side from a prefix of it: a terminal takes a leaf whose token satisfies it,
a production reference takes a node of that production whose children its
right-hand side derives, and the rest follow `Shapes`. `sat` decides the
terminal predicates; the fuel bounds the recursion. -/
def rhsRests (sat : CTok → Terminal → Bool) : Nat → Ebnf → List CTree → List (List CTree)
  | 0, _, _ => []
  | f + 1, e, ts =>
    match e with
    | .term x =>
      match ts with
      | .leaf t :: rest => if sat t x then [rest] else []
      | _ => []
    | .ref name =>
      match ts with
      | .node p kids :: rest =>
        if p = name then
          match production? name with
          | some pr => if (rhsRests sat f pr.rhs kids).any List.isEmpty then [rest] else []
          | none => []
        else []
      | _ => []
    | .seq [] => [ts]
    | .seq (x :: xs) => (rhsRests sat f x ts).flatMap (rhsRests sat f (.seq xs))
    | .alt xs => xs.flatMap fun x => rhsRests sat f x ts
    | .opt x => ts :: rhsRests sat f x ts
    | .star x => ts :: (rhsRests sat f x ts).flatMap (rhsRests sat f (.star x))
    | .plus x => (rhsRests sat f x ts).flatMap (rhsRests sat f (.star x))

/-! ## The example's diagnostic segments

A source record's segments start at its lines whose column-zero lower word
the FIRST set of `item` holds [GRAM-2]. The kernel cannot compute that FIRST
set, so the proof sorts the example's lines by the lower word they begin
with (`wordClass`): none, `alias`, `enum` or `fn`, and takes every choice of
which of the three words start a segment. The six lines that begin with
those words cut the example into six chunks, one item to each; the items of
a run of chunks are the run `runOf` of `exItems`. -/

/-- The maximal lower word's bytes at the start of some bytes. -/
def lowerBytesAt : Bytes → Option Bytes
  | [] => none
  | bs@(b :: rest) => if isLowerByte b then some (bs.take (spanWhile isLowerCont rest + 1)) else none

/-- The lines of a record from offset `pos`, a line beginning there when
`ls`: each line's offset and the record's bytes from it on. -/
def lineStarts : Nat → Bool → Bytes → List (Nat × Bytes)
  | _, _, [] => []
  | pos, ls, b :: rest => (if ls then [(pos, b :: rest)] else []) ++ lineStarts (pos + 1) (b == 0x0A) rest

/-- The bytes of `alias`. -/
def aliasB : Bytes := [97, 108, 105, 97, 115]

/-- The bytes of `enum`. -/
def enumB : Bytes := [101, 110, 117, 109]

/-- The bytes of `fn`. -/
def fnB : Bytes := [102, 110]

/-- The lower word some bytes begin with: 1 for `alias`, 2 for `enum`, 3 for
`fn`, 0 for none and 4 for any other. -/
def wordClass (bs : Bytes) : Nat :=
  if lowerBytesAt bs = some aliasB then 1
  else if lowerBytesAt bs = some enumB then 2
  else if lowerBytesAt bs = some fnB then 3
  else if lowerBytesAt bs = none then 0
  else 4

/-- Whether a line of a word class starts a segment, when `alias`, `enum`
and `fn` each start one or not. -/
def qOf (a e f : Bool) : Nat → Bool
  | 1 => a
  | 2 => e
  | 3 => f
  | _ => false

/-- The segment starts when `alias`, `enum` and `fn` each start a segment or
not. -/
def boundsAEF (a e f : Bool) : List Nat :=
  (if a then [0, 45] else []) ++ (if e then [93] else []) ++ (if f then [136, 407, 712] else [])

/-- The segments those starts give the worked example. -/
def segsFormula (a e f : Bool) : List (Nat × Nat) :=
  adjacent ((0 :: boundsAEF a e f ++ [1148]).eraseDups)

/-- The offsets of the six chunks and the record's end. -/
def offs : List Nat := [0, 45, 93, 136, 407, 712, 1148]

/-- The offset of a chunk boundary. -/
def offAt (i : Nat) : Nat := offs.getD i 0

/-- The bytes from chunk boundary `i` to chunk boundary `j`. -/
def sliceAt (i j : Nat) : Bytes := (exBytes.drop (offAt i)).take (offAt j - offAt i)

/-- The items from chunk `i` up to chunk `j`. -/
def runOf (i j : Nat) : List CTree := (exItems.drop i).take (j - i)

/-- The chunk boundaries of the segments when `alias`, `enum` and `fn` each
start a segment or not. -/
def cutOf (a e f : Bool) : List Nat :=
  [0] ++ (if a then [1] else []) ++ (if e then [2] else []) ++ (if f then [3, 4, 5] else []) ++ [6]

/-- Every pair of chunk boundaries that delimits a segment for some choice. -/
def allRanges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 6), (1, 2), (1, 3), (1, 6), (2, 3), (2, 6), (3, 4), (4, 5), (5, 6)]

/-- Whether a token is the one a `CTok` stands for. -/
def tokEq (u : Tok) (t : CTok) : Bool :=
  u.shape == t.shape && decide (u.text = String.ofList t.chars) && u.start == t.start && u.stop == t.stop

/-- Whether a list of tokens is the one a list of `CTok`s stands for. -/
def tokListEq : List Tok → List CTok → Bool
  | [], [] => true
  | u :: us, t :: ts => tokEq u t && tokListEq us ts
  | _, _ => false

/-- Whether raw formation of a segment from offset `s` gives the tokens a
list of `CTok`s stands for. -/
def formsTo (s : Nat) (bs : Bytes) (ts : List CTok) : Bool :=
  match formSegment s bs with
  | .ok us => tokListEq us ts
  | .error _ => false

end Kernel
