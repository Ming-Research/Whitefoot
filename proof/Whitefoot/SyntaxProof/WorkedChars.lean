module

public import Whitefoot.SyntaxProof.WorkedData

/-!
# The functions the kernel checks of a literal record evaluate

The kernel checks facts of a literal source record, the worked example's
(`WorkedData.lean`) or a program's of the first concurrent case
(`FirstCase.lean`), with these functions; `LiteralRecord.lean` proves from
those facts that the record derives its literal tree. The model's functions
read a token's text through `String.toList`, which the kernel cannot finish
on a long text (`WorkedData.lean`), and read the grammar's terminal
predicates and reserved words as constants, which the kernel evaluates again
at each use (`research/investigations/spec-redesign/LEAN-L2.md`, "What the
kernel evaluates"). The functions here are the same judgments over a
token's characters, with the tables passed in; each is proved equal to the
model's in `WorkedFacts.lean` or `WorkedToks.lean`, where the tables are the
model's, and evaluated by the kernel with the literal tables. With them, the
checker of derivation trees whose soundness `WorkedSound.lean` proves, and a
literal record's diagnostic segments.
-/

@[expose] public section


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

/-! ## A literal record's diagnostic segments

A source record's segments start at its lines whose column-zero lower word
the FIRST set of `item` holds [GRAM-2]. The kernel cannot compute that FIRST
set, so a proof lists the lower words a record's lines begin with
(`knownWords`) and takes every choice of which of them start a segment
(`startChoices`). The record's start, its lines that begin with one of those
words and its end cut it into chunks; a record's data gives their offsets
(`offAt`), every range of chunks some choice makes a segment, and for each
choice the chunk boundaries of its segments, and the kernel checks that the
segments `segsBy` gives each choice are those. The items of a range of
chunks are a run of the record's items (`runOf`). -/

/-- The maximal lower word's bytes at the start of some bytes. -/
def lowerBytesAt : Bytes → Option Bytes
  | [] => none
  | bs@(b :: rest) => if isLowerByte b then some (bs.take (spanWhile isLowerCont rest + 1)) else none

/-- The lines of a record from offset `pos`, a line beginning there when
`ls`: each line's offset and the record's bytes from it on. -/
def lineStarts : Nat → Bool → Bytes → List (Nat × Bytes)
  | _, _, [] => []
  | pos, ls, b :: rest => (if ls then [(pos, b :: rest)] else []) ++ lineStarts (pos + 1) (b == 0x0A) rest

/-- Whether the lower word `v` starts a segment when each word of `ws` does
as the flag of `c` at its place says; a word outside `ws` does not. -/
def wordPick : List Bytes → List Bool → Bytes → Bool
  | w :: ws, b :: c, v => if v = w then b else wordPick ws c v
  | _, _, _ => false

/-- The line test a choice `c` over the words `ws` gives: a line starts a
segment when it begins with a lower word the choice picks. -/
def lineQ (ws : List Bytes) (c : List Bool) (bs : Bytes) : Bool :=
  match lowerBytesAt bs with
  | none => false
  | some v => wordPick ws c v

/-- Whether a line begins with no lower word or with one of `ws`. -/
def knownWords (ws : List Bytes) (bs : Bytes) : Bool :=
  match lowerBytesAt bs with
  | none => true
  | some v => ws.any fun w => decide (v = w)

/-- The segments of a record whose starts are the lines `lineQ ws c`
selects, formed as `segments` forms them. -/
def segsBy (ws : List Bytes) (c : List Bool) (bs : Bytes) : List (Nat × Nat) :=
  adjacent ((0 :: ((lineStarts 0 true bs).filter fun x => lineQ ws c x.2).map (·.1) ++ [bs.length]).eraseDups)

/-- Every list of `n` flags. -/
def startChoices : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (startChoices n).flatMap fun c => [false :: c, true :: c]

/-- The offset of chunk boundary `i` of a record whose boundaries are `offs`. -/
def offAt (offs : List Nat) (i : Nat) : Nat := offs.getD i 0

/-- The bytes of a record from offset `s` up to `e`. -/
def sliceOf (bs : Bytes) (s e : Nat) : Bytes := (bs.drop s).take (e - s)

/-- The items from chunk `i` up to chunk `j`, one item to each chunk. -/
def runOf (items : List CTree) (i j : Nat) : List CTree := (items.drop i).take (j - i)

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
