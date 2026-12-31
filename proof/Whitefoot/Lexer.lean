module

public import Whitefoot.Grammar

/-!
# Raw lexical formation (FORM-1, FORM-3, FORM-4, FORM-5, FORM-8)

A record is a sequence of bytes. Raw lexical formation partitions each
diagnostic segment of it into tokens and trivia: at each cursor it judges the
encoding of the byte there [FORM-8], then takes exactly the maximal form of
FORM-3's token table whose start the bytes at the cursor match. A byte
sequence that takes no form is a raw lexical defect, which rejects the
record. Which defect a scan reports first, and the rule it cites, attribute
a rejection that the defect already decides; the scan here reports the first
one it meets.

Every token's bytes are ASCII: a non-ASCII scalar is a defect at every
cursor, inside a quoted candidate as outside it, so a token's text is a
string of ASCII characters.
-/

@[expose] public section


namespace Kernel

/-- The bytes of a record, each a number below 256. -/
abbrev Bytes := List Nat

-- spec FORM-8 446522b46f7c9079
-- spec FORM-8 5b056cba4681991d
/-- The length of the complete well-formed UTF-8 encoding of one Unicode
scalar value that begins the bytes, or `none` when they begin none: the
overlong forms, the surrogates and the values above U+10FFFF have no
well-formed encoding [FORM-8]. -/
def utf8Length : Bytes → Option Nat
  | [] => none
  | b :: rest =>
    let cont := fun (x : Nat) => 0x80 ≤ x && x ≤ 0xBF
    if b < 0x80 then some 1
    else if 0xC2 ≤ b && b ≤ 0xDF then
      match rest with
      | c :: _ => if cont c then some 2 else none
      | [] => none
    else if 0xE0 ≤ b && b ≤ 0xEF then
      match rest with
      | c1 :: c2 :: _ =>
        let lo := if b == 0xE0 then 0xA0 else 0x80
        let hi := if b == 0xED then 0x9F else 0xBF
        if lo ≤ c1 && c1 ≤ hi && cont c2 then some 3 else none
      | _ => none
    else if 0xF0 ≤ b && b ≤ 0xF4 then
      match rest with
      | c1 :: c2 :: c3 :: _ =>
        let lo := if b == 0xF0 then 0x90 else 0x80
        let hi := if b == 0xF4 then 0x8F else 0xBF
        if lo ≤ c1 && c1 ≤ hi && cont c2 && cont c3 then some 4 else none
      | _ => none
    else none

-- spec FORM-8 446522b46f7c9079
/-- A control byte that a record holds only inside a quoted candidate: one in
`0x00..0x1f` other than LF, or `0x7f` [FORM-8]. -/
def isControl (b : Nat) : Bool :=
  (b < 0x20 && b != 0x0A) || b == 0x7F

/-- The judgment whose failure rejects a record: raw lexical formation,
terminal membership, the value judgments of literals, grammar derivation and
the canonical rendering. Each is a marked judgment of chapters 3 and 4; which
rule a failure cites within its judgment is attribution. -/
inductive SyntaxClass where
  | raw
  | membership
  | value
  | derivation
  | rendering
  deriving DecidableEq, Repr, Inhabited

/-- A rejection of the syntactic judgments: the judgment that fails, the rule
the failure's condition belongs to, the half-open byte range of the record
the condition selects, and what was found. The rule and the range are the
attribution the model does not compare; the class is the verdict's reason. -/
structure SyntaxFailure where
  cls : SyntaxClass
  rule : String
  start : Nat
  stop : Nat
  what : String
  deriving Repr, Inhabited

-- spec FORM-3 aabbf8b5a0acbb59
/-- The context-free shape kind raw formation gives a token [FORM-3]. -/
inductive Shape where
  | lower
  | upper
  | label
  | opname
  | oper
  | num
  | chr
  | str
  | punct
  deriving DecidableEq, Repr, Inhabited

/-- A formed token: its shape, its exact bytes as ASCII text, and the
half-open byte range of the record it spans. -/
structure Tok where
  shape : Shape
  text : String
  start : Nat
  stop : Nat
  deriving Repr, Inhabited

/-- The string of a list of characters. -/
def charsText (cs : List Char) : String := cs.foldl String.push ""

/-- ASCII text of bytes. -/
def asciiText (bs : Bytes) : String :=
  bs.foldl (fun s b => s.push (Char.ofNat b)) ""

def isLowerByte (b : Nat) : Bool := 0x61 ≤ b && b ≤ 0x7A
def isUpperByte (b : Nat) : Bool := 0x41 ≤ b && b ≤ 0x5A
def isDigitByte (b : Nat) : Bool := 0x30 ≤ b && b ≤ 0x39
def isLetterByte (b : Nat) : Bool := isLowerByte b || isUpperByte b
/-- `[a-z0-9_]`. -/
def isLowerCont (b : Nat) : Bool := isLowerByte b || isDigitByte b || b == 0x5F
/-- `[A-Za-z0-9]`. -/
def isUpperCont (b : Nat) : Bool := isLetterByte b || isDigitByte b
/-- `[A-Za-z0-9_]`. -/
def isWordByte (b : Nat) : Bool := isLetterByte b || isDigitByte b || b == 0x5F

/-- The bytes of an ASCII string. -/
def bytesOf (s : String) : Bytes := s.toList.map Char.toNat

-- spec FORM-3 9975a629b2618adc
/-- The six mode suffixes that make a lower word an operation name, a closed
word set reserved from field binding [FORM-3]. -/
def modeWords : List String := ["wrap", "defined", "checked", "sat", "strict", "nearest"]

/-- The eight compound punctuation tokens [FORM-3]. -/
def compoundPunct : List String := ["->", "=>", "..", "==", "!=", "<=", ">=", "::"]

/-- The single-byte punctuation tokens [FORM-3]. -/
def singlePunct : List String :=
  ["(", ")", "{", "}", "[", "]", "<", ">", ",", ":", ";", ".", "=", "&", "^"]

/-- The length of the maximal prefix whose bytes satisfy `p`. -/
def spanWhile (p : Nat → Bool) : Bytes → Nat
  | [] => 0
  | b :: rest => if p b then spanWhile p rest + 1 else 0

-- spec FORM-3 9975a629b2618adc
/-- The mode suffix of an operation name after a lower word's base, when the
base is followed by `.`, then exactly one of the six words, then no ASCII
letter, digit or `_`: the length of `.` and the word. -/
def modeSuffix (after : Bytes) : Option Nat :=
  match after with
  | 0x2E :: tail =>
    modeWords.findSome? fun w =>
      let ws := bytesOf w
      if tail.take ws.length == ws && !((tail.drop ws.length).head?.map isWordByte |>.getD false) then
        some (ws.length + 1)
      else none
  | _ => none

-- spec FORM-3 66834628053cd860
/-- The length of a numeric form's run after its first byte: ASCII letters,
digits, `_` and `.`, a `+` or `-` only right after `e` or `E`, ending before
the first dot of `..`. `prev` is the byte before the run. -/
def numericRun (prev : Nat) : Bytes → Nat
  | [] => 0
  | 0x2E :: 0x2E :: _ => 0
  | b :: rest =>
    if isWordByte b || b == 0x2E || ((b == 0x2B || b == 0x2D) && (prev == 0x65 || prev == 0x45)) then
      numericRun b rest + 1
    else 0

/-- How a quoted candidate's interior ends: at its closing quote after `n`
bytes, or at a defect. -/
inductive Quoted where
  | closed (n : Nat)
  | defect (rule : String) (start stop : Nat) (what : String)

-- spec FORM-3 5861b9b9e54a2767
-- spec FORM-5 bb3f9eb7d05918de
-- spec FORM-8 5b056cba4681991d
/-- Scan a quoted candidate's interior from offset `pos`, the quote being `q`
and `opening` the offset of the opening quote: raw bytes `0x20` through `0x7e`
other than `\` and the quote, or two-byte escapes of `\` with `\`, `n`, `t`,
`r`, `u` or the quote, up to the first unescaped quote. Its defects are
[FORM-8]'s malformed encoding, judged first at each cursor and at a
backslash's follower, and [FORM-5]'s: a final backslash, a backslash
followed by another ASCII byte or by a non-ASCII scalar, a raw ASCII byte
outside the admitted set, a non-ASCII scalar, and an unterminated candidate,
which spans the opening quote through the end of the segment. -/
def scanQuoted (q opening : Nat) : Nat → Nat → Bytes → Quoted
  | 0, _, _ => .defect "FORM-5" opening opening "an interior longer than its segment"
  | _, pos, [] => .defect "FORM-5" opening pos "an unterminated quoted candidate"
  | fuel + 1, pos, bs@(b :: rest) =>
    match utf8Length bs with
    | none => .defect "FORM-8" pos (pos + 1) s!"the byte {b} begins no well-formed UTF-8 encoding"
    | some len =>
      if b == q then .closed (pos - opening - 1)
      else if b == 0x5C then
        match rest with
        | [] => .defect "FORM-5" pos (pos + 1) "a final backslash"
        | f :: rest' =>
          match utf8Length rest with
          | none => .defect "FORM-8" (pos + 1) (pos + 2) s!"the byte {f} begins no well-formed UTF-8 encoding"
          | some flen =>
            if flen > 1 then .defect "FORM-5" pos (pos + 1 + flen) "a backslash followed by a non-ASCII scalar"
            else if f == 0x5C || f == 0x6E || f == 0x74 || f == 0x72 || f == 0x75 || f == q then
              scanQuoted q opening fuel (pos + 2) rest'
            else .defect "FORM-5" pos (pos + 2) s!"the escape of the byte {f}"
      else if len > 1 then .defect "FORM-5" pos (pos + len) "a non-ASCII scalar inside a quoted candidate"
      else if 0x20 ≤ b && b ≤ 0x7E then scanQuoted q opening fuel (pos + 1) rest
      else .defect "FORM-5" pos (pos + 1) s!"the raw byte {b} inside a quoted candidate"

/-- What one cursor of raw formation gives: a token, trivia, or a defect,
with the number of bytes it takes. -/
inductive Formed where
  | token (shape : Shape) (len : Nat)
  | trivia (len : Nat)
  | defect (rule : String) (start stop : Nat) (what : String)

-- spec FORM-3 5c776bf93856e6c2
-- spec FORM-3 a1706f78e6b805fa
-- spec FORM-3 953d76235c5d08e6
-- spec FORM-3 8146baf06c792d17
-- spec FORM-3 9975a629b2618adc
-- spec FORM-3 3f2260c46e3b2169
-- spec FORM-3 b3a42a1f440e86d1
-- spec FORM-3 66834628053cd860
-- spec FORM-3 7f6e6703eb6ed793
-- spec FORM-3 d6d4bee3ac500268
-- spec FORM-3 8f9a4f7669fc2403
-- spec FORM-3 2081a2e8698d3362
-- spec FORM-3 744b3ee505c27055
-- spec FORM-3 aabbf8b5a0acbb59
-- spec FORM-1 86651e76a8718833
-- spec FORM-4 9f7363baf91526c2
-- spec FORM-8 446522b46f7c9079
-- spec FORM-8 5b056cba4681991d
/-- The maximal form at a cursor at offset `pos`, the bytes from the cursor to
the end of its segment being `bs` [FORM-3]. The encoding is judged first
[FORM-8]; then a valid non-ASCII scalar or an ASCII byte that begins no form
is an unknown byte [FORM-1], `//` and `/*` begin a comment [FORM-4], a `!`
not followed by `=` begins no form [FORM-1], and a `@` not followed by
`[a-z]` is a defect of its sigil [FORM-3]. -/
def formAt (pos : Nat) (bs : Bytes) : Formed :=
  match bs with
  | [] => .trivia 0
  | b :: rest =>
    match utf8Length bs with
    | none => .defect "FORM-8" pos (pos + 1) s!"the byte {b} begins no well-formed UTF-8 encoding"
    | some len =>
      if len > 1 then .defect "FORM-1" pos (pos + len) "a non-ASCII scalar outside a quoted candidate"
      else if isControl b then .defect "FORM-8" pos (pos + 1) s!"the control byte {b}"
      else if b == 0x2F && (rest.head? == some 0x2F || rest.head? == some 0x2A) then
        .defect "FORM-4" pos (pos + 2) "a comment prefix"
      else if b == 0x20 then .trivia (spanWhile (· == 0x20) bs)
      else if b == 0x0A then .trivia 1
      else if isLowerByte b then
        let base := spanWhile isLowerCont rest + 1
        match modeSuffix (bs.drop base) with
        | some n => .token .opname (base + n)
        | none => .token .lower base
      else if isUpperByte b then .token .upper (spanWhile isUpperCont rest + 1)
      else if b == 0x40 then
        match rest with
        | c :: more => if isLowerByte c then .token .label (spanWhile isLowerCont more + 2)
                       else .defect "FORM-3" pos (pos + 1) "a label sigil not followed by a lowercase letter"
        | [] => .defect "FORM-3" pos (pos + 1) "a label sigil at the end of its segment"
      else if isDigitByte b then .token .num (numericRun b rest + 1)
      else if b == 0x2D && (rest.head?.map isDigitByte |>.getD false) then
        match rest with
        | d :: more => .token .num (numericRun d more + 2)
        | [] => .token .num 1
      else if b == 0x2B || b == 0x2A || b == 0x2F || b == 0x25 ||
          (b == 0x2D && rest.head? != some 0x3E) then
        .token .oper (spanWhile isLowerByte rest + 1)
      else if b == 0x27 || b == 0x22 then
        match scanQuoted b pos (rest.length + 1) (pos + 1) rest with
        | .defect rule s e what => .defect rule s e what
        | .closed n =>
          if b == 0x27 then .token .chr (n + 2 + spanWhile isWordByte (rest.drop (n + 1)))
          else .token .str (n + 2)
      else
        let two := asciiText (bs.take 2)
        if compoundPunct.contains two then .token .punct 2
        else if b == 0x21 then .defect "FORM-1" pos (pos + 1) "a `!` not followed by `=`"
        else if singlePunct.contains (asciiText [b]) then .token .punct 1
        else .defect "FORM-1" pos (pos + 1) s!"the byte {b} begins no form"

-- spec FORM-3 5c776bf93856e6c2
/-- Raw formation of one segment from offset `pos`: its tokens in order, or
the first raw lexical defect. Each form takes at least one byte, so the
segment's length bounds the forms (`fuel`). -/
def formTokens : Nat → Nat → Bytes → Except SyntaxFailure (List Tok)
  | _, _, [] => .ok []
  | 0, pos, _ => .error { cls := .raw, rule := "FORM-3", start := pos, stop := pos, what := "no fuel" }
  | fuel + 1, pos, bs =>
    match formAt pos bs with
    | .defect rule s e what => .error { cls := .raw, rule, start := s, stop := e, what }
    | .trivia n =>
      if n == 0 then .ok [] else formTokens fuel (pos + n) (bs.drop n)
    | .token shape n =>
      let t : Tok := { shape, text := asciiText (bs.take n), start := pos, stop := pos + n }
      match formTokens fuel (pos + n) (bs.drop n) with
      | .ok ts => .ok (t :: ts)
      | .error e => .error e

/-- Raw formation of the bytes of a segment that starts at offset `pos`. -/
def formSegment (pos : Nat) (bs : Bytes) : Except SyntaxFailure (List Tok) :=
  formTokens (bs.length + 1) pos bs

end Kernel
