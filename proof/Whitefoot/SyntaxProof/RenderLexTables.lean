import Whitefoot.SyntaxProof.Embedded

/-!
# Terminal pairs at a boundary in a rendering

Each nonterminal has two masks. LAST holds the possible last terminals.
For the other mask, take each possible first terminal and collect the
terminals that cannot immediately precede it. With these two masks one
intersection suffices at each cut of a lowered rule.

The literals use the grammar's FIRST table to compute nullability and the
second mask. Only nullability needs that table in the proof. Both masks
are checked for closure directly on the rules, so nothing relies on the
native computation of first terminals or the iteration bound for LAST.
-/

namespace Kernel.RenderLex

/-- A field step has a name on its right. On its left the grammar can end
a place with a name, a close delimiter or a dereference. -/
def fieldName (t : Terminal) : Bool := t == .ident || t == .typeid

def placeEnd (t : Terminal) : Bool :=
  fieldName t || t == .fixed ")" || t == .fixed "]" || t == .fixed "^"

/-- A range can also follow a literal. The comma and opening parenthesis
admit the rest marker in a pattern. -/
def rangeEnd (t : Terminal) : Bool :=
  placeEnd t || t == .literal || t == .digits || t == .fixed "," || t == .fixed "("

/-- Each row gives a class on the left and a class on the right whose
concatenation needs to be ruled out. The two sides can be tabulated
separately, so the kernel need only compare spellings once per row. -/
def hazards : List ((Terminal → Bool) × (Terminal → Bool)) :=
  [(fun a => a == .fixed ".", fun b => !fieldName b),
   (fun a => !placeEnd a, fun b => b == .fixed "."),
   (fun a => !rangeEnd a, fun b => b == .fixed ".."),
   (fun a => a == .fixed "<", fun b => b == .fixed "=" || b == .fixed "==" || b == .fixed "=>"),
   (fun a => a == .fixed "-" || a == .fixed "=", fun b => b == .fixed ">"),
   (fun a => a == .fixed ":", fun b => b == .fixed ":" || b == .fixed "::")]

def pairSafe (a b : Terminal) : Bool := !hazards.any fun h => h.1 a && h.2 b

/-- A bit for each terminal in a class. -/
def termMask (p : Terminal → Bool) : List Terminal → Nat
  | [] => 0
  | a :: rest => (if p a then 1 else 0) ||| (termMask p rest <<< 1)

/-- Left terminals excluded by the right terminal. -/
def unsafeLeft (rows : List (Nat × (Terminal → Bool))) (b : Terminal) : Nat :=
  rows.foldr (fun row m => if row.2 b then row.1 ||| m else m) 0

def unsafeMasks (ts : List Terminal) : List Nat :=
  ts.map (unsafeLeft (hazards.map fun h => (termMask h.1 ts, h.2)))

abbrev Rules := List (Nat × List ISym)

def nullable (eps : List Bool) : ISym → Bool
  | .t _ => false
  | .n a => eps.getD a false

def lastMask (last : List Nat) : ISym → Nat
  | .t i => bit i
  | .n a => last.getD a 0

/-- The rightmost nonempty symbol can precede a nullable suffix. -/
def ends (eps : List Bool) (last : List Nat) : List ISym → Nat
  | [] => 0
  | x :: xs => (if xs.all (nullable eps) then lastMask last x else 0) ||| ends eps last xs

def lastTable (rs : Rules) (eps : List Bool) : List Nat := Id.run do
  let mut table := Array.replicate eps.length 0
  for _ in [0:eps.length + 1] do
    let old := table.toList
    for (a, rhs) in rs do
      table := table.set! a (table.getD a 0 ||| ends eps old rhs)
    if table.toList == old then break
  return table.toList

def firstBlocked (bad : List Nat) (f : F2) : Nat :=
  (maskIndices f.firsts).foldl (fun m i => m ||| bad.getD i 0) 0

def blocked (bad before : List Nat) : ISym → Nat
  | .t i => bad.getD i 0
  | .n a => before.getD a 0

def begins (eps : List Bool) (bad before : List Nat) : List ISym → Nat
  | [] => 0
  | x :: xs => blocked bad before x ||| (if nullable eps x then begins eps bad before xs else 0)

def lastClosed (eps : List Bool) (last : List Nat) (rs : Rules) : Bool :=
  rs.all fun (a, rhs) => (ends eps last rhs ||| last.getD a 0) == last.getD a 0

def firstClosed (eps : List Bool) (bad before : List Nat) (rs : Rules) : Bool :=
  rs.all fun (a, rhs) => (begins eps bad before rhs ||| before.getD a 0) == before.getD a 0

/-- For each left position, consider all right positions up to and including
the first one that cannot derive the empty string. -/
def adjacent (eps : List Bool) (last bad before : List Nat) : List ISym → Bool
  | [] => true
  | x :: xs => (lastMask last x &&& begins eps bad before xs) == 0 &&
      adjacent eps last bad before xs

def pairsOK (eps : List Bool) (last bad before : List Nat) (rs : Rules) : Bool :=
  rs.all fun r => adjacent eps last bad before r.2

/-! ## Literal inputs to the kernel checks -/

/-- A tag distinguishes an external predicate from a fixed spelling. -/
private def tag : Terminal → Nat
  | .fixed _ => 0
  | .digits => 1
  | .ident => 2
  | .typeid => 3
  | .label => 4
  | .opname => 5
  | .literal => 6
  | .string => 7

private def decode (s : String) : Nat → Terminal
  | 0 => .fixed s
  | 1 => .digits
  | 2 => .ident
  | 3 => .typeid
  | 4 => .label
  | 5 => .opname
  | 6 => .literal
  | _ => .string

def terminals : List Terminal :=
  List.zipWith decode
    (strs% grammarTerms.map fun t => match t with | .fixed s => s | _ => "")
    (nats% grammarTerms.map tag)

def epsLit : List Bool :=
  (nats% firstLit.map fun f => if f.eps then 1 else 0).map (· != 0)

def lastLit : List Nat := nats% lastTable rulesLit epsLit

/-- Keep the left classes as numbers so that each class is computed only
once, even if many right terminals exclude it. -/
def leftLit : List Nat := nats% hazards.map fun h => termMask h.1 terminals

def badLit : List Nat := nats% unsafeMasks terminals

def beforeLit : List Nat := nats% firstLit.map (firstBlocked badLit)

section
open Lean Elab Command
elab "#ms " tag:ident " in " cmd:command : command => do
  let start ← IO.monoMsNow
  elabCommand cmd
  let stop ← IO.monoMsNow
  logError m!"{tag.getId} took {stop - start} ms"
end

set_option Elab.async false

#ms terminals_eq in
theorem terminals_eq : grammarTerms = terminals := by decide +kernel

#ms eps_eq in
theorem eps_eq : firstLit.map (·.eps) = epsLit := by decide +kernel

#ms left_eq in
theorem left_eq : hazards.map (fun h => termMask h.1 terminals) = leftLit := by decide +kernel

#ms bad_eq in
theorem bad_eq : terminals.map (unsafeLeft (leftLit.zip (hazards.map Prod.snd))) = badLit := by
  decide +kernel

theorem unsafe_eq : unsafeMasks grammarTerms = badLit := by
  rw [terminals_eq, ← bad_eq, ← left_eq]
  rfl

#ms last_ok in
theorem last_ok : lastClosed epsLit lastLit rulesLit = true := by decide +kernel

#ms first_ok in
theorem first_ok : firstClosed epsLit badLit beforeLit rulesLit = true := by decide +kernel

#ms pairs_ok in
theorem pairs_ok : pairsOK epsLit lastLit badLit beforeLit rulesLit = true := by decide +kernel

end Kernel.RenderLex
