import Whitefoot.SyntaxProof.Embedded
import Whitefoot.SyntaxProof.WorkedTables

/-!
# Finite checks of the lowered grammar data

The kernel compares the names in the lowered grammar with the names at
the embedded indices. First occurrences and bounds then need only numeric
comparisons. The overlap check reads the verified token of each fixed atom
by terminal index. `GrammarData.lean` relates these checks to the model.
-/

namespace Kernel.GrammarData

/-- A fixed atom is encoded by the index past the last external predicate
and its spelling. -/
def externalTerms : List Terminal :=
  [.digits, .ident, .typeid, .label, .opname, .literal, .string]

def termsLit : List Terminal :=
  List.zipWith (fun i s => externalTerms.getD i (.fixed s))
    (nats% grammarTerms.map fun t => externalTerms.idxOf t)
    (strs% grammarTerms.map fun | .fixed s => s | _ => "")

/-- Look up a symbol without searching by name. -/
def readSymbol : ISym → GramSym
  | .t i => .t (termsLit.getD i default)
  | .n i => .n (namesLit.getD i default)

def readRule (r : Nat × List ISym) : Rule :=
  ⟨namesLit.getD r.1 default, r.2.map readSymbol⟩

def fields (r : Rule) := (r.lhs, r.rhs)

def inBounds : ISym → Bool
  | .t i => decide (i < termsLit.length)
  | .n i => decide (i < namesLit.length)

def termNumber : ISym → Option Nat
  | .t i => some i
  | .n _ => none

def termNumbers (rs : List (Nat × List ISym)) : List Nat :=
  rs.flatMap fun r => r.2.filterMap termNumber

/-- Terminal membership observes only the token's shape and text. -/
def atomToken : Terminal → Option (Shape × String)
  | .fixed s =>
    match formSegment 0 (bytesOf s) with
    | .ok [t] => some (t.shape, t.text)
    | _ => none
  | _ => none

def shapes : List Shape :=
  [.lower, .upper, .label, .opname, .oper, .num, .chr, .str, .punct]

/-- Each fixed entry requires one token with exactly the atom's spelling.
The other entries keep token and terminal indices aligned. -/
def atomToksLit : List (Option (Shape × String)) :=
  List.zipWith (fun (t : Terminal) i => match t with
    | .fixed s => some (shapes.getD i default, s)
    | _ => none) termsLit
    (nats% grammarTerms.map fun t => shapes.idxOf ((atomToken t).getD default).1)

/-- Only IDENT consults the grammar's reserved words. -/
def satisfiesWith (words : List String) (t : Tok) : Terminal → Bool
  | .ident => t.shape == .lower && !words.contains t.text
  | e => satisfies t e

def tokenSat (words : List String) (e : Terminal) : Option (Shape × String) → Bool
  | some (shape, text) => satisfiesWith words ⟨shape, text, 0, 0⟩ e
  | none => false

/-- `laOverlap` with its grammar data and the tokens of fixed atoms supplied. -/
def laOverlapWith (terms : Array Terminal) (eof : Nat) (words : List String)
    (tokens : List (Option (Shape × String))) (i j : Nat) : Bool :=
  if i == j then true
  else if i == eof || j == eof then false
  else
    match terms.getD i default, terms.getD j default with
    | .fixed a, .fixed b => a == b
    | .fixed _, e => tokenSat words e (tokens.getD i none)
    | e, .fixed _ => tokenSat words e (tokens.getD j none)
    | _, _ => false

def masks (n : Nat) (overlap : Nat → Nat → Bool) : List Nat :=
  (Array.ofFn (n := n) fun i =>
    (List.range n).foldl (fun m j => if overlap i.val j then m ||| bit j else m) 0).toList

/-- Compare the UTF-8 bytes directly. Strict order of the byte lists
suffices to distinguish names. -/
def nameBytes (s : String) : List UInt8 := s.toByteArray.data.toList

/-- Visit the name table in byte order. The kernel checks both the
permutation of the indices and the strict comparisons of adjacent names. -/
def byName : List Nat :=
  nats% (List.range namesLit.length).mergeSort fun i j =>
    decide (nameBytes (namesLit.getD i default) < nameBytes (namesLit.getD j default))

def increasing : List String → Bool
  | x :: y :: rest => decide (nameBytes x < nameBytes y) && increasing (y :: rest)
  | _ => true

set_option maxHeartbeats 4000000

theorem ruleFields :
    bnf.map fields = (rulesLit.map readRule).map fields := by
  decide +kernel

theorem namesSorted :
    byName.length = namesLit.length ∧ (byName.all fun i => decide (i < namesLit.length)) = true ∧
    increasing (byName.map fun i => namesLit.getD i default) = true := by
  decide +kernel

theorem termsDistinct : termsLit.Nodup := by
  decide +kernel

theorem ruleBounds : (rulesLit.all fun r =>
    decide (r.1 < namesLit.length) && r.2.all inBounds) = true := by
  decide +kernel

theorem nameOrder :
    (rulesLit.map Prod.fst).eraseDups = List.range namesLit.length := by
  decide +kernel

theorem termOrder :
    (termNumbers rulesLit).eraseDups = List.range termsLit.length := by
  decide +kernel

theorem productions_eq : namesLit.map isProductionName = productionsLit := by
  decide +kernel

theorem starts_eq : startNames.map (fun s => listIndex s namesLit) = startsLit := by
  decide +kernel

theorem count_eq : termsLit.length + 1 = nLaLit := by
  decide +kernel

theorem atoms_eq : termsLit.map atomToken = atomToksLit := by
  decide +kernel

theorem masks_eq :
    masks nLaLit (laOverlapWith termsLit.toArray (nLaLit - 1) wordsLit atomToksLit) =
      overlapLit := by
  decide +kernel

end Kernel.GrammarData

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

abbrev Kernel.GrammarData.reservedLit := @Kernel.wordsLit

theorem Kernel.GrammarData.reserved_eq :
    type_of% @Kernel.reservedWords_eq := @Kernel.reservedWords_eq
