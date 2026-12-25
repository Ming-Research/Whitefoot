import Fixtures.DeclaredPlaces
import Fixtures.FirstCaseCorners

/-!
# One name at different places of two types, where places nest (#1973)

Beside the programs of `OwnedFieldsTesting.lean`, each selecting from a binding
of its own, these select below another field, inside another place's subscript,
in a second function, in a match within a match, in a value `match` and below
a reference. What each reads is read off its text by TYPE-5, which numbers a
field in its own type's declaration, and TYPE-6, by which a variant belongs to
its enum.
-/

namespace DeclaredPlaces.SharedNamesTesting

open Kernel Fixture

private def report (what text : String) (holds : List (String × SPos × Int)) : IO Unit := do
  let ran := match treeOf text with
    | none => ["the text derives no tree"]
    | some tree =>
      let o := Kernel.run ({ source := readSource tree, params } : SourceCode) {} 900
      if FirstCaseCorners.endsWith (some o) 0 then [] else [FirstCaseCorners.shown (some o)]
  let bad := ran ++ holds.filterMap fun (x, pos, n) =>
    if endHolds text x pos n then none else some s!"{x} never holds {n}"
  unless bad.isEmpty do throw (IO.userError s!"{what}: {bad}")

private def structs := "struct Pair {\n  left: u64;\n  right: u64;\n}\n\nstruct Swapped {\n  right: u64;\n  left: u64;\n}\n\n"

private def pair := "  let p = Pair(left: 1_u64, right: 2_u64);"
private def swapped := "  let s = Swapped(right: 3_u64, left: 4_u64);"

#eval report "one parameter name in three functions" (program (structs ++
    "fn of_pair(p: Pair) -> r: u64 pure {\n  return p.left;\n}\n\n" ++
    "fn of_swapped(p: Swapped) -> r: u64 pure {\n  return p.left;\n}\n\n" ++
    "fn through(p: &Swapped) -> r: u64 reads(p.right) {\n  return p^.right;\n}\n\n")
  [pair, swapped, "  let a = of_pair(p: p);", "  let b = of_swapped(p: s);", "  let c = through(p: &s);"])
  [("a", [2], 1), ("b", [3], 4), ("c", [4], 3)]

#eval report "fields below fields" (program (structs ++ "struct Outer {\n  right: Swapped;\n  left: Pair;\n}\n\n")
  [pair, swapped, "  let o = Outer(right: s, left: p);", "  let a = o.left.left;", "  let b = o.right.left;",
   "  set o.right.left = 9_u64;", "  let c = o.right.left;", "  let d = o.left.left;", "  let r = &o.right;",
   "  let e = r^.left;", "  let f = r^.right;"])
  [("a", [3], 1), ("b", [4], 4), ("c", [6], 9), ("d", [7], 1), ("e", [9], 9), ("f", [10], 3)]

-- The offset of one type's element is a field of the other type.
#eval report "a field in another place's subscript" (program
    "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\nstruct Line {\n  cells: Array<u64, 3>;\n  used: u64;\n}\n\n"
  ["  let zeros = array_filled::<u64, 3>(value: 7_u64);", "  let r = Row(used: 2_u64, cells: zeros);",
   "  let w = Line(cells: zeros, used: 1_u64);", "  set w.cells[r.used] = 8_u64;", "  set r.cells[w.used] = 6_u64;",
   "  let a = w.cells[2_u64];", "  let b = r.cells[1_u64];", "  let c = w.cells[w.used];", "  let d = r.cells[r.used];"])
  [("a", [5], 8), ("b", [6], 6), ("c", [7], 7), ("d", [8], 7)]

#eval report "fields as a loop's end, operands and a condition" (program structs
  ["  let p = Pair(left: 3_u64, right: 1_u64);", "  let s = Swapped(right: 5_u64, left: 2_u64);", "  let k = 0_u64;",
   "  for (i in 0_u64..s.left) {", "    set k = k +wrap s.right;", "  }", "  let a = k;",
   "  if p.left == 3_u64 {", "    set k = p.right;", "  }", "  let b = k;"])
  [("a", [4], 10), ("b", [6], 1)]

private def enums := "enum First {\n  Made(a: u64, b: u64);\n}\n\nenum Second {\n  Empty();\n  Made(b: u64, a: u64);\n}\n\n"

private def made := ["  let x = First::Made(a: 1_u64, b: 2_u64);", "  let y = Second::Made(b: 3_u64, a: 4_u64);"]

#eval report "a match in an arm of the other enum" (program (enums ++ "enum Both {\n  Pack(inner: Second, whole: First);\n}\n\n")
  (made ++ ["  let w = Pack(inner: y, whole: x);", "  let z = 0_u64;", "  let v = 0_u64;", "  match w {",
   "    Pack(inner: i, whole: m) => {", "      match i {", "        Empty() => {", "        }",
   "        Made(b: g, a: h) => {", "          match m {", "            Made(a: k, b: l) => {", "              set z = h;",
   "              set v = k;", "            }", "          }", "        }", "      }", "    }", "  }",
   "  let e = z;", "  let f = v;"]))
  [("e", [6], 4), ("f", [7], 1)]

#eval report "a value match" (program enums (made ++ ["  let q = match y {", "    Empty() => {", "      give 0_u64;", "    }",
   "    Made(b: g, a: h) => {", "      give h;", "    }", "  }", "  let e = q;"]))
  [("e", [3], 4)]

#eval report "a match on a field and through a reference to it"
  (program (enums ++ "struct Hold {\n  one: First;\n  two: Second;\n}\n\nstruct Turned {\n  two: First;\n  one: Second;\n}\n\n")
  (made ++ ["  let t = Hold(one: x, two: y);", "  let u = Turned(two: x, one: y);", "  let z = 0_u64;",
   "  match t.two {", "    Empty() => {", "    }", "    Made(b: g, a: h) => {", "      set z = h;", "    }", "  }", "  let e = z;",
   "  match u.two {", "    Made(a: g, b: h) => {", "      set z = h;", "    }", "  }", "  let f = z;",
   "  let r = &u;", "  match r^.one {", "    Empty() => {", "    }", "    Made(b: g, a: h) => {", "      set z = g^;", "    }", "  }",
   "  let i = z;", "  let j = r^.one.Made.a;"]))
  [("e", [6], 4), ("f", [8], 2), ("i", [11], 3), ("j", [12], 4)]

-- `Ok` and `Err` here are not the prelude's, whose tags are the other way round.
#eval report "variants the prelude names too" (program
    "enum Mine {\n  Err(code: u64, error: u64);\n  Ok(note: u64, value: u64);\n}\n\n"
  ["  let m = Mine::Ok(note: 5_u64, value: 6_u64);", "  let z = 0_u64;", "  match m {", "    Err(..) => {", "    }",
   "    Ok(note: n, value: v) => {", "      set z = v;", "    }", "  }", "  let e = z;", "  let c = m.Ok.value;"])
  [("e", [3], 6), ("c", [4], 6)]

end DeclaredPlaces.SharedNamesTesting
