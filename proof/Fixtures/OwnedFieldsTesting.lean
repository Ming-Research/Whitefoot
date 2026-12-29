import Fixtures.DeclaredPlaces
import Fixtures.FirstCaseCorners

/-!
# Fields that types declare under one name at different places (#1973)

A field is numbered in the order of its type's declaration and a payload
field in its variant's [TYPE-5], and a variant belongs to its enum [TYPE-6].
So one name stands at different places of two types, and what a program reads
is read off its text.
-/

namespace DeclaredPlaces.OwnedFieldsTesting

open Kernel Fixture

private def ranTo (text : String) (params : RowParams := params) : List String :=
  match treeOf text with
  | none => ["the text derives no tree"]
  | some tree =>
    let o := Kernel.run ({ source := readSource tree, params } : SourceCode) {} 900
    if FirstCaseCorners.endsWith (some o) 0 then [] else [FirstCaseCorners.shown (some o)]

private def report (what text : String) (holds : List (String × SPos × Int)) : IO Unit := do
  let bad := ranTo text ++ holds.filterMap fun (x, pos, n) =>
    if endHolds text x pos n then none else some s!"{x} never holds {n}"
  unless bad.isEmpty do throw (IO.userError s!"{what}: {bad}")

private def structs := "struct Pair {\n  left: u64;\n  right: u64;\n}\n\nstruct Swapped {\n  right: u64;\n  left: u64;\n}\n\n"

#eval report "two structs" (program structs [
  "  let p = Pair(left: 1_u64, right: 2_u64);", "  let s = Swapped(right: 3_u64, left: 4_u64);",
  "  let a = p.left;", "  let b = s.left;", "  set s.left = 5_u64;", "  let c = s.left;", "  let r = &s;",
  "  let d = r^.right;"]) [("a", [2], 1), ("b", [3], 4), ("c", [5], 5), ("d", [7], 3)]

private def shape := "enum Shape {\n  Wide(w: u64, h: u64);\n  Tall(h: u64, w: u64);\n}\n\n"

#eval report "two variants of an enum" (program shape [
  "  let x = Wide(w: 1_u64, h: 2_u64);", "  let y = Tall(h: 3_u64, w: 4_u64);",
  "  let a = x.Wide.h;", "  let b = y.Tall.h;"]) [("a", [2], 2), ("b", [3], 3)]

private def enums := "enum First {\n  Made(a: u64, b: u64);\n}\n\nenum Second {\n  Empty();\n  Made(b: u64, a: u64);\n}\n\n"

#eval report "a variant's name in two enums, by its place" (program enums [
  "  let x = First::Made(a: 1_u64, b: 2_u64);", "  let y = Second::Made(b: 3_u64, a: 4_u64);",
  "  let c = x.Made.a;", "  let d = y.Made.a;"]) [("c", [2], 1), ("d", [3], 4)]

#eval report "a variant's name in two enums, by an arm" (program enums [
  "  let y = Second::Made(b: 3_u64, a: 4_u64);", "  let z = 0_u64;",
  "  match y {", "    Empty() => {", "      set z = 9_u64;", "    }", "    Made(b: g, a: h) => {", "      set z = h;", "    }", "  }",
  "  let e = z;"]) [("e", [3], 4)]

private def turned := "enum First {\n  Made(a: u64, b: u64);\n}\n\nenum Second {\n  Made(b: u64, a: u64);\n}\n\n"

-- Both enums give the variant the tag 0, so its fields alone tell them apart.
#eval report "a variant's name in two enums at one tag" (program turned [
  "  let x = First::Made(a: 1_u64, b: 2_u64);", "  let y = Second::Made(b: 3_u64, a: 4_u64);", "  let z = 0_u64;",
  "  match x {", "    Made(a: g, b: h) => {", "      set z = g;", "    }", "  }", "  let e = z;",
  "  match &y {", "    Made(b: g, a: h) => {", "      set z = h^;", "    }", "  }", "  let f = z;"]) [("e", [4], 1), ("f", [6], 4)]

private def book := "struct Book {\n  shelf: u64;\n  pages: u64;\n}\n\nstruct Folder {\n  pages: u64;\n}\n\n"

-- A field of a struct may be named as the page selector is [TYPE-10].
#eval report "a field named pages" (program book [
  "  let b = Book(shelf: 1_u64, pages: 2_u64);", "  let f = Folder(pages: 3_u64);",
  "  let c = b.pages;", "  let d = f.pages;"]) [("c", [2], 2), ("d", [3], 3)]

-- An array has no field, so a struct's field of that name is no answer for it.
-- `Fixture.params` gives no measure, so the row asks for a field here.
#eval show IO Unit from do
  let stopped := ranTo (program "struct Tape {\n  len: u64;\n}\n\n" [
    "  let xs = array_filled::<u64, 4>(value: 7_u64);", "  let n = xs.len;"]) Fixture.params
  unless stopped == ["stopped with [([], Kernel.Stop.stuck \"a field place waits for part L4\")]"] do
    throw (IO.userError s!"a field's name on an array: {stopped}")

end DeclaredPlaces.OwnedFieldsTesting
