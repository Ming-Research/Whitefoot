module

public import Whitefoot.Derive

/-!
# Diagnostic segments (GRAM-2)

A record's raw bytes are cut into diagnostic segments at its declaration
starts, or at a graph record's row starts, and each segment is judged on its
own: its raw formation, its terminal membership and its derivation see only
its own bytes [GRAM-2, FORM-3].
-/

@[expose] public section


namespace Kernel

/-- Whether a record is a source record, deriving `program`, or a graph
record, deriving `graph_file` [GRAM-2]. -/
inductive RecordKind where
  | source
  | graph
  deriving DecidableEq, Repr, Inhabited

/-- The production a whole record of a kind derives. -/
def RecordKind.start : RecordKind → String
  | .source => "program"
  | .graph => "graph_file"

/-- The production each segment of a record of a kind derives. -/
def RecordKind.segmentStart : RecordKind → String
  | .source => "program"
  | .graph => "graph_segment"

/-- The maximal lower word at the start of the bytes: the complete
`[a-z][a-z0-9_]*` sequence there [GRAM-2]. -/
def lowerWordAt : Bytes → Option String
  | [] => none
  | bs@(b :: rest) => if isLowerByte b then some (asciiText (bs.take (spanWhile isLowerCont rest + 1))) else none

/-- The terminal predicates that begin a production's nonempty strings: its
FIRST set. -/
def firstTerms (name : String) : List Terminal :=
  (maskIndices (first2.getD (ntIndex name) F2.empty).firsts).filterMap fun i => termsArray[i]?

-- spec GRAM-2 2bd9a9920bc36a07
/-- Whether a line that begins the bytes is a start: for a source record, its
column-zero maximal lower word is a fixed terminal in the FIRST set of
`item`; for a graph record, it satisfies a first-terminal predicate of
`package_decl`, `module_row` or `entry_decl` [GRAM-2]. -/
def isStart (kind : RecordKind) (bs : Bytes) : Bool :=
  match lowerWordAt bs with
  | none => false
  | some w =>
    match kind with
    | .source => (firstTerms "item").contains (.fixed w)
    | .graph =>
      let tok : Tok := { shape := .lower, text := w, start := 0, stop := 0 }
      (["package_decl", "module_row", "entry_decl"].flatMap firstTerms).any (satisfies tok)

/-- The offsets of the starts of a record's lines, from offset `pos`, a line
beginning at offset zero or after an LF, that are starts of its kind. -/
def startsFrom (kind : RecordKind) (acc : List Nat) (pos : Nat) (lineStart : Bool) : Bytes → List Nat
  | [] => acc.reverse
  | bs@(b :: rest) =>
    let acc' := if lineStart && isStart kind bs then pos :: acc else acc
    startsFrom kind acc' (pos + 1) (b == 0x0A) rest

/-- Adjacent pairs of a list. -/
def adjacent : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: adjacent (b :: rest)
  | _ => []

-- spec GRAM-2 2bd9a9920bc36a07
/-- The half-open byte ranges of a record's diagnostic segments: its
boundaries are its start, each start of its kind and its end; each distinct
pair of adjacent boundaries delimits one segment, and an empty record has one
empty segment [GRAM-2]. -/
def segments (kind : RecordKind) (bs : Bytes) : List (Nat × Nat) :=
  if bs.isEmpty then [(0, 0)]
  else adjacent ((0 :: startsFrom kind [] 0 true bs ++ [bs.length]).eraseDups)

-- spec FORM-3 5c776bf93856e6c2
-- spec FORM-3 9e260310892805a0
-- spec FORM-7 c4f0c6ad48296c42
-- spec GRAM-2 2bd9a9920bc36a07
-- spec FORM-1 e52652ea9b4d0009
-- spec FORM-3 86e843a985cebd96
-- spec FORM-4 56ac261adf00a47b
-- spec FORM-5 ccb2afbb79f6fff9
-- spec FORM-8 56ac261adf00a47b
-- spec GRAM-1 bdcba1b8d5a6388d
/-- The judgment of one segment, from offset `pos`: the failures of its first
failing step, in step order raw lexical formation, terminal membership with
the value judgments of its literals, and the segment's derivation; empty
when the segment passes. Which failure of a step a rejection reports is
attribution. -/
def judgeSegment (kind : RecordKind) (pos : Nat) (bs : Bytes) : List SyntaxFailure × List Tok :=
  match formSegment pos bs with
  | .error e => ([e], [])
  | .ok toks =>
    let mem := toks.filterMap fun t =>
      if (tokSats t).isEmpty then
        some ({ cls := .membership, rule := membershipOwner t, start := t.start, stop := t.stop, what := t.text } : SyntaxFailure)
      else none
    let val := toks.filterMap fun t =>
      if !(tokSats t).isEmpty && !valueLegal t then
        some ({ cls := .value, rule := "FORM-7", start := t.start, stop := t.stop, what := t.text } : SyntaxFailure)
      else none
    if !(mem.isEmpty && val.isEmpty) then (mem ++ val, toks)
    else
      match derive kind.segmentStart toks with
      | .ok _ => ([], toks)
      | .error e => ([e], toks)

end Kernel
