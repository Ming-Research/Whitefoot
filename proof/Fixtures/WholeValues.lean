import Fixtures.StateJudgments

/-!
# Two whole values of a program compared [REL-1, OP-16]

`==` of two values is the comparison of all their parts, so an invariant that
states it is derived where every part is known equal and refused where one part
is not, whether or not the program names that part. Beside each accepted
program stands a near one that is false at some arrival.
-/

namespace WholeValues

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

def check (what text : String) (refused : Refusals := {}) : IO Unit := do
  let bad := Judged.problems { what, text, refused } ++ unfinished what text (paramsFor [])
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-- A function of two values of the type `ty`. -/
def two (decls ty : String) (pres body : List String) : String :=
  fnProgram s!"same(p: {ty}, r: {ty}) -> made: u64 pure" (pres.map ("requires " ++ ·)) (body ++ ["return 0_u64;"]) decls

def whole : List String := ["invariant whole: p == r;"]
def differs : List String := ["invariant differs: p != r;"]

#eval check "a copy" (two pairOnly "Pair" [] ["let q = p;", "invariant whole: q == p;"])
#eval check "a copy and another" (two pairOnly "Pair" [] ["let q = p;", "invariant whole: q == r;"]) { invariant := 1 }

/-! An enum in the payload of another. -/

def nested : String :=
  "enum Inner {\n  Low();\n  High(size: u64);\n}\n\nenum Outer {\n  Bare();\n  Held(inner: Inner, more: u64);\n}\n\n"
def held : List String := ["p is Held", "r is Held", "p.Held.more == r.Held.more"]
def high : List String := ["p.Held.inner is High", "r.Held.inner is High"]
def sizes : String := "p.Held.inner.High.size == r.Held.inner.High.size"

#eval check "nested payloads" (two nested "Outer" (held ++ high ++ [sizes]) whole)
#eval check "nested payload unknown" (two nested "Outer" (held ++ high) whole) { invariant := 1 }
#eval check "nested empty" (two nested "Outer" (held ++ ["p.Held.inner is Low", "r.Held.inner is Low"]) whole)
#eval check "nested variant unknown" (two nested "Outer" (held ++ ["p.Held.inner is Low"]) whole) { invariant := 1 }
#eval check "nested variants differ"
  (two nested "Outer" (held ++ ["p.Held.inner is Low", "r.Held.inner is High"]) differs)

/-! Parts that their types' ranges alone settle: the tag of an enum with one
variant, and two bytes that are each at least 255. -/

def single : String := "enum Kind {\n  Only();\n}\n\nstruct Marked {\n  kind: Kind;\n  x: u64;\n}\n\n"
def bytes : String := "struct Bytes {\n  a: u8;\n  b: u8;\n}\n\n"
def full : List String := ["p.a >= 255_u8", "r.a >= 255_u8"]

#eval check "one variant" (two single "Marked" ["p.x == r.x"] whole)
#eval check "one variant, a field unknown" (two single "Marked" [] whole) { invariant := 1 }
#eval check "full bytes" (two bytes "Bytes" (full ++ ["p.b == r.b"]) whole)
#eval check "full bytes, one not" (two bytes "Bytes" (full.drop 1 ++ ["p.b == r.b"]) whole) { invariant := 1 }

/-! The same tag compared in a range clause, by a guard or a conclusion that
does not name the bound variable. -/

def beside (pres posts body : List String) (decls : String := single) (ty : String := "Marked") : String :=
  fnProgram s!"same(p: {ty}, r: {ty}, a: Array<u64, 2>) -> made: u64 pure"
    ("requires 1_u64 <= a.len" :: pres ++ posts) (body ++ ["return 0_u64;"]) decls
def first : List String := ["invariant first: band(band(p.x >= 0_u64, r.x >= 0_u64), a[0_u64] <= 3_u64);"]
def guarded : String := "requires forall low(k in 0_u64..a.len) when p == r: a[k] <= 3_u64"
def joined : String := "requires forall low(k in 0_u64..a.len): bor(p != r, a[k] <= 3_u64)"
def never : List String := ["ensures forall low(k in 0_u64..a.len) when p != r: a[k] <= 3_u64"]

#eval check "a known guard" (beside ["requires p.x == r.x", guarded] [] first)
#eval check "an unknown guard" (beside [guarded] [] first) { invariant := 1 }
#eval check "a known conclusion" (beside ["requires p.x == r.x", joined] [] first)
#eval check "an unknown conclusion" (beside [joined] [] first) { invariant := 1 }
#eval check "a guard that never holds" (beside ["requires p.x == r.x"] never [])
#eval check "a guard that may hold" (beside [] never []) { exit := 1 }

/-! The unconditional field comparisons supply typed roots for the guard
even when the invariant reads only the array. Each field still matters. -/

def alone : List String := ["invariant first: a[0_u64] <= 3_u64;"]

#eval check "a guard of values not read" (beside ["requires p.x == r.x", guarded] [] alone)
#eval check "a guard missing x" (beside [guarded] [] alone) { invariant := 1 }
#eval check "a guard of integers not read"
  (beside ["requires p.left == r.left", "requires p.right == r.right", guarded] [] alone pairOnly "Pair")
#eval check "a guard missing right"
  (beside ["requires p.left == r.left", guarded] [] alone pairOnly "Pair") { invariant := 1 }

/-! A clause over the elements of two arrays, of a struct with 40 fields. Its
conclusion reads 80 integers of its own. -/

def wide : String := "struct Wide {\n" ++ String.join ((List.range 40).map (s!"  g{·}: u64;\n")) ++ "}\n\n"
def overWide (pres posts body : List String) : String :=
  fnProgram "same(a: Array<Wide, 2>, b: Array<Wide, 2>) -> made: u64 pure"
    ("requires a.len == b.len" :: pres ++ posts) (body ++ ["return 0_u64;"]) wide
def fields (count : Nat) : List String :=
  (List.range count).map fun i => s!"requires forall same{i}(k in 0_u64..a.len): a[k].g{i} == b[k].g{i}"
def rows : List String := ["ensures forall whole(k in 0_u64..a.len): a[k] == b[k]"]
def both : List String := ["requires forall both(k in 0_u64..a.len): a[k] == b[k], a[k].g0 <= 3_u64"]

#eval check "wide rows" (overWide (fields 40) rows [])
#eval check "wide rows, one field unknown" (overWide (fields 39) rows []) { exit := 1 }
#eval check "beside a wide equality" (overWide both [] ["invariant low: a[0_u64].g0 <= 3_u64;"])
#eval check "beside a wide equality, too low" (overWide both [] ["invariant low: a[0_u64].g0 <= 2_u64;"]) { invariant := 1 }

/-! A branch on a comparison of two values. -/

def arms (yes no after : List String) (decls : String := single) (ty : String := "Marked") : String :=
  two decls ty [] (["if p == r {"] ++ yes.map ("  " ++ ·) ++ ["} else {"] ++ no.map ("  " ++ ·) ++ ["}"] ++ after)

#eval check "arms of a comparison" (arms whole differs [])
#eval check "arms exchanged" (arms differs whole []) { invariant := 2 }
#eval check "equal after the arms" (arms whole differs whole) { invariant := 1 }
#eval check "different after the arms" (arms whole differs differs) { invariant := 1 }

/-! The two values differ in the second arm, and the tag has one variant, so it
is `x` that differs. That arm's goal reads no tag. Of two integers it may be
either. -/

#eval check "the other field differs" (arms whole ["invariant other: p.x != r.x;"] [])
#eval check "either field may differ" (arms whole ["invariant other: p.left != r.left;"] [] pairOnly "Pair") { invariant := 1 }

/-! A computed truth value that no branch has made a fact. Whether it is true
rests on the tag too. -/

def computed (pres : List String) : String :=
  two single "Marked" pres
    ["let equal = p == r;", "invariant known: band(band(p.x >= 0_u64, r.x >= 0_u64), equal is True);"]

#eval check "a computed equality" (computed ["p.x == r.x"])
#eval check "a computed equality, a field unknown" (computed []) { invariant := 1 }

/-! A struct with an array in it. The first is a limit (`LEAN-L9/1205.md`): all
parts are known equal, and no comparison of all parts covers an array. The
second does not follow. -/

def row : String := "struct Row {\n  items: Array<u64, 2>;\n  n: u64;\n}\n\n"
def items : List String := ["p.n == r.n", "p.items[0_u64] == r.items[0_u64]", "p.items[1_u64] == r.items[1_u64]"]

#eval check "an array in a struct" (two row "Row" items whole) { invariant := 1 }
#eval check "an array in a struct, one element unknown" (two row "Row" (items.take 2) whole) { invariant := 1 }

/-! `unchanged` of an element is no equality of two values: a field written and
given back leaves every field equal, and the clause is refused. -/

#eval check "written and given back"
  (include_str "../../tests/conformance/cases/msr3-neg-an-element-whose-field-is-written-and-given-back.wf") { exit := 1 }

end WholeValues
