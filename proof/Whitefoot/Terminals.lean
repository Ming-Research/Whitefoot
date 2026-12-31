module

public import Whitefoot.Literals

/-!
# Terminal membership (FORM-3, FORM-5, FORM-7, GRAM-1)

After raw formation, each formed token is tested against every terminal
predicate of the complete grammar, independently of grammar position, and
keeps every match [FORM-3]. A token with no match rejects its record. A
token that satisfies `literal` or `STRING` then has its value judged
[FORM-7].
-/

@[expose] public section


namespace Kernel

-- spec FORM-3 a83cfbc809ae01dc
/-- The lowercase spellings that the grammar's exact fixed atoms produce,
which IDENT excludes [FORM-3]. -/
def reservedWords : List String :=
  fixedAtoms.filter fun s =>
    match s.toList with
    | c :: cs => ('a' ≤ c && c ≤ 'z') && cs.all (fun x => ('a' ≤ x && x ≤ 'z') || x.isDigit || x == '_')
    | [] => false

-- spec FORM-5 92734ae248c77ffc
-- spec FORM-5 2312036cb07cbfdf
-- spec FORM-5 8972fc0763c90633
/-- The literal shape of a token, when it has one: a numeric-form token of an
integer, float or generic shape, a character-form token, or the fixed atom
`unit` [FORM-5]. -/
def literalShape? (t : Tok) : Option LiteralShape :=
  match t.shape with
  | .num => numericShape t.text
  | .chr => charShape t.text
  | .lower => if t.text == "unit" then some .unit else none
  | _ => none

-- spec FORM-3 a83cfbc809ae01dc
-- spec GRAM-1 b6827a7eb1261cb3
-- spec GRAM-1 d52277df76464631
-- spec FORM-5 23b4157ec39b2e5a
-- spec FORM-5 2312036cb07cbfdf
/-- Whether a formed token satisfies a terminal predicate: a fixed atom by its
exact bytes; the pattern `"[0-9]+"` by a numeric-form token of decimal digits
alone; IDENT by a lower word that no fixed atom spells; TYPEID, LABEL and
OPNAME by their shapes; `literal` by a literal shape, the fixed atom `unit`
included; STRING by a STRING-form token whose interior is a sequence of text
items [GRAM-1, FORM-3, FORM-5]. -/
def satisfies (t : Tok) : Terminal → Bool
  | .fixed s => t.text == s
  | .digits => t.shape == .num && !t.text.toList.isEmpty && t.text.toList.all Char.isDigit
  | .ident => t.shape == .lower && !reservedWords.contains t.text
  | .typeid => t.shape == .upper
  | .label => t.shape == .label
  | .opname => t.shape == .opname
  | .literal => (literalShape? t).isSome
  | .string => t.shape == .str && (stringItems t.text).isSome

-- spec FORM-3 49b0e6f845564baf
-- spec FORM-3 9e260310892805a0
-- spec FORM-5 bb3f9eb7d05918de
-- spec GRAM-1 704ca409ca90107d
/-- The rule that owns a spelling no terminal predicate matches: [GRAM-1] for
an operator-form token, [FORM-5] for a numeric, character or STRING
spelling, and [FORM-3] for a word, label or punctuation spelling. An
operator-form token matches a predicate only when its suffix is empty or one
of the four of `infix_op`, so the others fail here. Which rule is cited is
attribution; the class is terminal membership. -/
def membershipOwner (t : Tok) : String :=
  match t.shape with
  | .oper => "GRAM-1"
  | .num | .chr | .str => "FORM-5"
  | _ => "FORM-3"

-- spec FORM-7 c9cc57a8ff5c4756
-- spec FORM-7 b11b712228c7ea10
/-- Whether a token that satisfies `literal` or STRING denotes its value in
that value's one spelling [FORM-7]; every other token has no value judgment.
The items of a STRING are text items, each judged as in a character
literal. -/
def valueLegal (t : Tok) : Bool :=
  match literalShape? t with
  | some shape => shape.legal
  | none =>
    if t.shape == .str then
      match stringItems t.text with
      | some items => items.all (·.legal 0x22)
      | none => true
    else true

end Kernel
