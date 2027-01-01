import Fixtures.StateJudgments

/-!
# Whole values and joined ranges where other forms meet them [REL-1, OP-16, REF-4, STATE-4]

The expected verdict of each program is what the named rules say, and the
compiler's own check gives the same one. Beside each accepted program stands a
refused one that lacks one fact.
-/

namespace WholeValuesTesting

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

def check (what text : String) (refused : Refusals := {}) : IO Unit := do
  let bad := Judged.problems { what, text, refused } ++ unfinished what text (paramsFor [])
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

/-- A function of two values of the type `ty`. -/
def two (decls ty : String) (pres body : List String) : String :=
  fnProgram s!"same(p: {ty}, r: {ty}) -> made: u64 pure" (pres.map ("requires " ++ ·)) (body ++ ["return 0_u64;"]) decls

def whole : List String := ["invariant whole: p == r;"]
def differs : List String := ["invariant differs: p != r;"]
def single : String := "enum Kind {\n  Only();\n}\n\nstruct Marked {\n  kind: Kind;\n  x: u64;\n}\n\n"
def bytes : String := "struct Bytes {\n  a: u8;\n  b: u8;\n}\n\n"

/-- How many calls and how many loop headers of a program are refused, which
`stateRejections` does not join [REL-6, STATE-5]. -/
def owing (text : String) : Option (Nat × Nat) :=
  (treeOf text).map fun tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    let prm := paramsFor []
    let c := Kernel.srcCode prm (sourceParams src (fnInfos tree src d) d) src
    let here := fun (p : SPt) (acts : List (Act _)) => (stateAt c srcDerives p).map (·.applyAll acts)
    ((callRejections c srcDerives).length, (SymCode.order c).countP fun q => match SymCode.into c q with
      | .header e eacts h => (here e eacts).any fun entering => (headerRejection srcDerives h entering
          ((SymCode.nextInputs c q).filterMap fun (p, acts) => here p acts)).isSome
      | _ => false)

def checkOwing (what text : String) (calls headers : Nat := 0) (refused : Refusals := {}) : IO Unit := do
  check what text refused
  unless owing text == some (calls, headers) do throw (IO.userError s!"{what}: calls and headers {repr (owing text)}")

def pairs (pres body : List String) : String := two pairOnly "Pair" pres body
def kept : String := "invariant whole: q == p;"

/-! ## Values built, changed and joined [STATE-3, STATE-4] -/

#eval check "built of its parts" (pairs [] ["let q = Pair(left: p.left, right: p.right);", kept])
#eval check "built of another's part" (pairs [] ["let q = Pair(left: p.left, right: r.right);", kept]) { invariant := 1 }
#eval check "a part given back" (pairs [] ["let q = p;", "set q.left = 5_u64;", "set q.left = p.left;", kept])
#eval check "a part changed" (pairs [] ["let q = p;", "set q.left = 5_u64;", kept]) { invariant := 1 }

def oneArm (set : String) : List String := ["let q = p;", "if p.left == 1_u64 {", "  " ++ set, "}", kept]
#eval check "an arm gives an equal value" (pairs ["p == r"] (oneArm "set q = r;"))
#eval check "an arm gives another value" (pairs [] (oneArm "set q = r;")) { invariant := 1 }
#eval check "an arm gives an equal part" (pairs [] (oneArm "set q.right = p.right;"))
#eval check "an arm gives another part" (pairs [] (oneArm "set q.right = r.right;")) { invariant := 1 }

/-! ## An equality beside other relations [REL-1, DER-1] -/

#eval check "what must differ" (pairs ["p != r", "p.left == r.left"] ["invariant other: p.right != r.right;"])
#eval check "what may differ" (pairs ["p != r"] ["invariant other: p.right != r.right;"]) { invariant := 1 }
#eval check "the other member fails" (pairs ["bor(p == r, p.left == 3_u64)", "p.left <= 2_u64"] whole)
#eval check "the other member may hold" (pairs ["bor(p == r, p.left == 3_u64)"] whole) { invariant := 1 }
#eval check "exactly one holds" (pairs ["bxor(p == r, p.left == 3_u64)", "p.left <= 2_u64"] whole)
#eval check "either one holds" (pairs ["bxor(p == r, p.left == 3_u64)"] whole) { invariant := 1 }

/-! ## Other types. Two variants may name their fields alike. -/

def unitField : String := "struct Unit {\n  u: unit;\n  x: u64;\n}\n\n"
#eval check "a field of unit" (two unitField "Unit" ["p.x == r.x"] whole)
#eval check "a field beside unit unknown" (two unitField "Unit" [] whole) { invariant := 1 }
#eval check "an enum with one variant" (two "enum Kind {\n  Only();\n}\n\n" "Kind" [] whole)

def alike : String := "struct In {\n  a: u64;\n  b: u64;\n}\n\nenum Ch {\n  L(i: In);\n  R(i: In, a: u64);\n}\n\n"
def right : List String := ["p is R", "r is R", "p.R.i == r.R.i", "p.R.a == r.R.a"]
#eval check "fields named alike" (two alike "Ch" right whole)
#eval check "fields named alike, one unknown" (two alike "Ch" (right.take 3) whole) { invariant := 1 }
#eval check "a payload's struct differs"
  (two alike "Ch" ["p != r", "p is R", "r is R", "p.R.a == r.R.a"] ["invariant other: p.R.i != r.R.i;"])

/-! A type with no variant has no range [STATE-2: "a value whose type has one or
more variants holds one of them"], so nothing follows from comparing such
fields: neither `==` nor `!=`, nor a bound of another field. -/

def never : String := "enum Never {\n}\n\nstruct N {\n  n: Never;\n  x: u64;\n}\n\n"
#eval check "a field with no variant" (two never "N" ["p.x == r.x"] whole) { invariant := 1 }
#eval check "a field with no variant, different" (two never "N" ["p.x == r.x"] differs) { invariant := 1 }
#eval check "a bound beside a field with no variant" (two never "N" [] ["invariant low: band(p == r, p.x <= 3_u64);"])
  { invariant := 1 }
#eval check "the bound alone" (two never "N" [] ["invariant low: p.x <= 3_u64;"]) { invariant := 1 }

/-! ## Results, calls and loops [REL-3, REL-6, CALL-6, STATE-5] -/

def same (result : String) : String :=
  fnProgram "same(p: Pair, r: Pair) -> made: Pair pure" ["ensures made == p"] [s!"return {result};"] pairOnly
#eval check "a result equal to an argument" (same "Pair(left: p.left, right: p.right)")
#eval check "a result with another part" (same "Pair(left: p.left, right: 0_u64)") { exit := 1 }

def needs : String := pairOnly ++ "fn need(p: Pair, r: Pair) -> made: u64 pure contract {\n  requires p == r;\n} {\n  return 0_u64;\n}\n\n"
#eval checkOwing "an argument equal to another" (two needs "Pair" [] ["let q = p;", "let n = need(p: p, r: q);"])
#eval checkOwing "an argument not known equal" (two needs "Pair" [] ["let n = need(p: p, r: r);"]) (calls := 1)

def around (body : List String) : String :=
  pairs [] (["let q = p;", "for (", "  i in 0_u64..3_u64,", "  invariant same: q == p", ") {"] ++ body.map ("  " ++ ·) ++ ["}", kept])
#eval checkOwing "a part given back in a loop" (around ["set q.left = i;", "set q.left = p.left;"])
#eval checkOwing "a part changed in a loop" (around ["set q.left = i;"]) (headers := 1)

/-! ## Elements under a clause's variable

What the type of a part states holds of each element too [STATE-2]. -/

def elements (pres posts body : List String) (decls : String := single) (ty : String := "Marked") : String :=
  fnProgram s!"same(a: Array<{ty}, 2>, b: Array<{ty}, 2>, r: {ty}) -> made: u64 pure"
    (["requires a.len == b.len", "requires 1_u64 <= a.len"] ++ pres ++ posts) (body ++ ["return 0_u64;"]) decls
def eachX : List String := ["requires forall sx(k in 0_u64..a.len): a[k].x == b[k].x"]
def equalRows : List String := ["ensures forall whole(k in 0_u64..a.len): a[k] == b[k]"]
#eval check "elements with one variant" (elements eachX equalRows [])
#eval check "elements with one variant, a field unknown" (elements [] equalRows []) { exit := 1 }

/-! A limit (`LEAN-L9/1205.md`): a clause known to hold says nothing of the range
of an element it reads under its variable, so a guard or a conclusion that rests
on such a range does not settle. This is so of integers too. The goal's own
reads have their ranges. -/

def firstX : List String := ["requires a[0_u64].x == r.x"]
def lowFirst : List String := ["invariant first: band(r.x >= 0_u64, a[0_u64].x <= 3_u64);"]
def whenEqual : List String := ["requires forall low(k in 0_u64..a.len) when a[k] == r: a[k].x <= 3_u64"]
#eval check "a guard over each element" (elements (firstX ++ whenEqual) [] lowFirst) { invariant := 1 }
#eval check "a guard over each element, a field unknown" (elements whenEqual [] lowFirst) { invariant := 1 }
def unlessDifferent : List String := ["requires forall low(k in 0_u64..a.len): bor(a[k] != r, a[k].x <= 3_u64)"]
#eval check "a conclusion over each element" (elements (firstX ++ unlessDifferent) [] lowFirst) { invariant := 1 }
#eval check "a conclusion over each element, a field unknown" (elements unlessDifferent [] lowFirst) { invariant := 1 }
def whenDifferent : List String := ["ensures forall low(k in 0_u64..a.len) when a[k] != b[k]: a[k].x <= 3_u64"]
#eval check "a goal's guard that never holds" (elements eachX whenDifferent [])
#eval check "a goal's guard that may hold" (elements [] whenDifferent []) { exit := 1 }
#eval check "a goal's guard past a byte's range"
  (elements [] ["ensures forall low(k in 0_u64..a.len) when a[k].a > 255_u8: a[k].b <= 3_u8"] [] bytes "Bytes")
#eval check "a goal's guard at a byte's last value"
  (elements [] ["ensures forall low(k in 0_u64..a.len) when a[k].a >= 255_u8: a[k].b <= 3_u8"] [] bytes "Bytes") { exit := 1 }

def fullFirst : List String := ["requires r.a >= 255_u8", "requires a[0_u64].b == r.b",
  "requires forall low(k in 0_u64..a.len) when a[k] == r: a[k].b <= 3_u8"]
def lowByte : List String := ["invariant first: band(r.b >= 0_u8, a[0_u64].b <= 3_u8);"]
#eval check "a guard over full bytes" (elements ("requires a[0_u64].a >= 255_u8" :: fullFirst) [] lowByte bytes "Bytes")
  { invariant := 1 }
#eval check "a guard over bytes, one not full" (elements fullFirst [] lowByte bytes "Bytes") { invariant := 1 }

/-! A limit (`LEAN-L9/1205.md`): the clauses equate `a` and `c` through `b`, which
the first goal does not read. The second reads it. -/

def chained (goal : String) (second : Bool := true) : String :=
  fnProgram "same(a: Array<Pair, 2>, b: Array<Pair, 2>, c: Array<Pair, 2>) -> made: u64 pure"
    (["requires a.len == b.len", "requires b.len == c.len", "requires forall ab(k in 0_u64..a.len): a[k] == b[k]"] ++
      (if second then ["requires forall bc(k in 0_u64..a.len): c[k] == b[k]"] else []) ++
      [s!"ensures forall ac(k in 0_u64..a.len): {goal}"]) ["return 0_u64;"] pairOnly
#eval check "through rows not read" (chained "a[k] == c[k]") { exit := 1 }
#eval check "through rows read" (chained "band(b[k].left >= 0_u64, a[k] == c[k])")
#eval check "rows not connected" (chained "band(b[k].left >= 0_u64, a[k] == c[k])" false) { exit := 1 }

/-! ## The ends of a joined range [REF-4, STATE-4] -/

/-- `x` is `v[0..2]`, and the range `other` where `a` is 1. -/
def ranged (other : String) (before after : List String) (clauses : List String := []) (decls : String := "") : String :=
  fnProgram "pick(a: u64, m: u64) -> r: u64 pure" (clauses.map ("requires " ++ ·))
    (["let v = array_filled::<u64, 4>(value: 1_u64);"] ++ before ++ ["let x = &v[0_u64..2_u64];", "if a == 1_u64 {",
      s!"  set x = &{other};", "}"] ++ after ++ ["return a;"]) decls

/-- The offset 1 is inside both ranges and the offset 2 is not. -/
def inBoth (what other : String) (before : List String := []) (clauses : List String := []) (decls : String := "") :
    IO Unit := do
  check what (ranged other before ["set x^[1_u64] = 5_u64;"] clauses decls)
  check s!"{what}, past it" (ranged other before ["set x^[2_u64] = 5_u64;"] clauses decls) { subscript := 1 }

#eval inBoth "an end computed from a parameter" "v[m..hi]" ["let hi = m + 2_u64;"] ["m <= 2_u64"]
#eval inBoth "an end computed from literals" "v[1_u64..j]" ["let j = 1_u64 + 2_u64;"]
#eval inBoth "an end that is a length" "v[2_u64..n]" ["let n = v.len;"]
#eval inBoth "a range of another array" "w[3_u64..6_u64]" ["let w = array_filled::<u64, 8>(value: 1_u64);"]

def lengthAs (after : List String) (other : String := "v[1_u64..4_u64]") : String := ranged other [] after
#eval check "a joined length as an offset" (lengthAs ["let n = x^.len;", "set v[n] = 2_u64;"])
#eval check "a joined length past the end" (lengthAs ["let n = x^.len;", "set v[n] = 2_u64;"] "v[0_u64..4_u64]") { subscript := 1 }

/-- A relation reads the length through the reference. -/
def bounded (c : String) : String := lengthAs [s!"invariant bound: {c};"]
#eval check "a joined length at most" (bounded "x^.len <= 3_u64")
#eval check "a joined length at most, too low" (bounded "x^.len <= 2_u64") { invariant := 1 }
#eval check "a joined length at least" (bounded "2_u64 <= x^.len")
#eval check "a joined length at least, too high" (bounded "3_u64 <= x^.len") { invariant := 1 }

#eval check "a joined length of two equal ones" (lengthAs ["invariant bound: x^.len == 2_u64;"] "v[1_u64..3_u64]")

/-- Joined twice, the second time from a range of three elements. -/
def twice (most : Nat) : String :=
  lengthAs ["if m == 1_u64 {", "  set x = &v[0_u64..1_u64];", "}", s!"invariant bound: x^.len <= {most}_u64;"]
#eval check "a length joined twice" (twice 3)
#eval check "a length joined twice, too low" (twice 2) { invariant := 1 }

def iterated (least : Nat) : String :=
  fnProgram "pick(a: u64) -> r: u64 pure" [] ["let v = array_filled::<u64, 4>(value: 1_u64);", "let x = &v[0_u64..2_u64];",
    "for (", "  i in 0_u64..3_u64,", s!"  invariant some: {least}_u64 <= x^.len", ") {", "  set x = &v[i..3_u64];", "}", "return a;"]
#eval checkOwing "a range bound in a loop" (iterated 1)
#eval checkOwing "a range bound in a loop, too short" (iterated 2) (headers := 1)

end WholeValuesTesting
