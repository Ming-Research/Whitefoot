import Fixtures.DeclaredPlaces
import Whitefoot.StateAcceptance

/-!
# More references to a run of elements (#1834)

Programs beside those of `PartEdges.lean`: empty runs, runs below a field and
below a received array, a run whose endpoint its own call overwrites, runs
bound again, runs that overlap, a recursive function over runs, and runs
passed where a call's value goes to a condition, a match, an assignment, a
return or a delivery. Each run of a program is compared with its symbolic
code at every step, and each point's transfer is formed and goes on
(`codeProblems`).

What a run holds is read off the draft: a formation captures both endpoints
once, and a range step over a run's referent selects among its elements
[REF-4]; a reference keeps the path it was formed with until an assignment
binds it again [REF-1]; a write changes the place it reaches, for every
reference to it [REF-2, STATE-3]; a call writes what its row names through
each argument [CALL-6, EFF-5].
-/

namespace DeclaredPlaces.RunReferencesTesting

open Kernel Fixture

/-- A program, the values bindings of `main` hold in its run, each by its name
and its statement, and values the state at a statement must not derive. -/
private structure Trial where
  what : String
  text : String
  holds : List (String × SPos × Int) := []
  stale : List (SPos × String × Int) := []

private def Trial.failures (t : Trial) : List String :=
  problems t.what t.text ++ unfinished t.what t.text ++
    (t.holds.filterMap fun (x, pos, n) =>
      if endHolds t.text x pos n then none else some s!"{t.what}: {x} never holds {n}") ++
    t.stale.filterMap fun (pos, x, n) =>
      if (derivedValues t.text pos x [n]).isEmpty then none else some s!"{t.what}: the state at {pos} derives {x} = {n}"

private def report (what : String) (ts : List Trial) : IO Unit := do
  let bad := ts.flatMap Trial.failures
  unless bad.isEmpty do throw (IO.userError (what ++ ":\n" ++ "\n".intercalate bad))

private def fnText (header : String) (body : List String) : String :=
  s!"fn {header} \{\n" ++ String.join (body.map ("  " ++ · ++ "\n")) ++ "}\n\n"

private def markDecl := fnText "mark(part: &[u64]) -> made: u64 writes(part)" ["set part^[0_u64] = 9_u64;", "return 3_u64;"]
private def peekDecl := fnText "peek(part: &[u64]) -> made: u64 reads(part)" ["return part^[0_u64];"]
private def ones := "let v = array_filled::<u64, 3>(value: 1_u64);"

/-- `body` after an array of three ones, then its elements: `v[1]` is 9 and
the others stay 1, and the state after the write does not derive the 1. -/
private def marking (what decls : String) (body : List String) (statements : Nat) (holds : List (String × SPos × Int) := []) : Trial :=
  { what, text := program decls (([ones] ++ body ++ ["let e = v[1_u64];", "let o = v[0_u64];", "let u = v[2_u64];", "let g = u;"]).map ("  " ++ ·))
    holds := holds ++ [("e", [statements + 1], 9), ("o", [statements + 2], 1), ("u", [statements + 3], 1)],
    stale := [([statements + 2], "e", 1)] }

private def plain (what decls : String) (body : List String) (holds : List (String × SPos × Int)) (stale : List (SPos × String × Int) := []) : Trial :=
  { what, text := program decls (body.map ("  " ++ ·)), holds, stale }

/-! ## Where a run is taken -/

private def rowDecl := "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n"
private def row := [ones, "let r = Row(used: 5_u64, cells: v);"]
private def cells := ["let e = r.cells[1_u64];", "let o = r.cells[0_u64];", "let u = r.used;", "let g = u;"]

private def places : List Trial := [
  plain "empty runs, passed and taken again" (fnText "skip(part: &[u64]) -> made: u64 pure" ["let rest = &part^[0_u64..0_u64];", "return 3_u64;"])
    [ones, "let part = &v[1_u64..1_u64];", "let rest = &part^[0_u64..0_u64];", "let last = &v[3_u64..3_u64];", "let x = skip(part: part);",
     "let y = skip(part: &v[3_u64..3_u64]);", "let z = v[1_u64];"] [("x", [4], 3), ("y", [5], 3), ("z", [6], 1)],
  marking "run of a received array" (fnText "fix(a: &Array<u64, 3>) -> made: u64 writes(a)"
      ["let part = &a^[1_u64..3_u64];", "set part^[0_u64] = 9_u64;", "let rest = &part^[0_u64..1_u64];", "return rest^[0_u64];"])
    ["let x = fix(a: &v);"] 1 [("x", [1], 9)],
  marking "run of an array through a local reference" markDecl
    ["let h = &v;", "let part = &h^[0_u64..2_u64];", "set part^[1_u64] = 5_u64;", "let a = v[1_u64];", "mark(part: &h^[1_u64..2_u64]);"] 5
    [("a", [4], 5)],
  plain "run of a field" rowDecl (row ++ ["let part = &r.cells[1_u64..3_u64];", "set part^[0_u64] = 9_u64;"] ++ cells)
    [("e", [4], 9), ("o", [5], 1), ("u", [6], 5)] [([5], "e", 1)],
  plain "run taken of a run of a field, through a reference" (rowDecl ++ markDecl)
    (row ++ ["let h = &r;", "let part = &h^.cells[0_u64..3_u64];", "let rest = &part^[1_u64..3_u64];", "mark(part: rest);"] ++ cells)
    [("e", [6], 9), ("o", [7], 1), ("u", [8], 5)] [([7], "e", 1)],
  plain "run of a field passed where it is formed" (rowDecl ++ markDecl) (row ++ ["mark(part: &r.cells[1_u64..2_u64]);"] ++ cells)
    [("e", [3], 9), ("o", [4], 1), ("u", [5], 5)] [([4], "e", 1)],
  marking "run of a run of a run" "" ["let a = &v[0_u64..3_u64];", "let b = &a^[1_u64..3_u64];", "let c = &b^[0_u64..1_u64];",
    "set c^[0_u64] = 9_u64;", "let x = a^[1_u64];", "let y = b^[0_u64];"] 6 [("x", [5], 9), ("y", [6], 9)],
  marking "run whose endpoint is an element of its parent" "" ["let part = &v[0_u64..3_u64];", "let rest = &part^[part^[0_u64]..3_u64];",
    "set part^[0_u64] = 1_u64;", "set rest^[0_u64] = 9_u64;"] 4]

#eval report "places of runs" places

/-! ## What a run keeps, and what a write changes -/

private def keeps : List Trial := [
  marking "run beside a reference to its endpoint, both written by the call"
    (fnText "poke(slot: &u64, part: &[u64]) -> made: u64 writes(slot), writes(part)"
      ["set slot^ = 0_u64;", "set part^[0_u64] = 9_u64;", "return part^[0_u64];"])
    ["let i = 1_u64;", "let x = poke(slot: &i, part: &v[i..3_u64]);", "let j = i;"] 3 [("x", [2], 9), ("j", [3], 0)],
  marking "element written beside the run" "" ["let part = &v[1_u64..3_u64];", "let a = part^[0_u64];", "set v[1_u64] = 9_u64;",
    "let b = part^[0_u64];", "let c = b;"] 5 [("a", [2], 1), ("b", [4], 9)],
  plain "stale element of a run" "" [ones, "let part = &v[1_u64..3_u64];", "let i = 1_u64;", "set v[i] = 9_u64;", "let b = part^[0_u64];",
    "let c = b;"] [("b", [4], 9)] [([5], "b", 1)],
  plain "overlapping runs" "" [ones, "let p = &v[0_u64..2_u64];", "let q = &v[1_u64..3_u64];", "set p^[1_u64] = 9_u64;", "let a = q^[0_u64];",
    "let b = q^[1_u64];", "let c = b;"] [("a", [4], 9), ("b", [5], 1)] [([5], "a", 1)],
  plain "offset that changes" "" [ones, "set v[2_u64] = 4_u64;", "let part = &v[1_u64..3_u64];", "let i = 0_u64;", "let a = part^[i];",
    "set i = 1_u64;", "let b = part^[i];", "let c = b;"] [("a", [4], 1), ("b", [6], 4)] [([7], "b", 1)],
  plain "offset read from the run" "" [ones, "set v[2_u64] = 4_u64;", "let part = &v[1_u64..3_u64];", "let b = part^[part^[0_u64]];", "let c = b;"]
    [("b", [3], 4)] [([4], "b", 1)],
  marking "run bound again, written and passed" markDecl ["let part = &v[0_u64..2_u64];", "set part = &v[1_u64..3_u64];", "mark(part: part);",
    "let a = part^[0_u64];"] 4 [("a", [4], 9)],
  marking "run bound again in a loop" markDecl ["let part = &v[1_u64..2_u64];", "for (i in 0_u64..2_u64) {", "  mark(part: part);",
    "  set part = &v[1_u64..3_u64];", "}"] 2,
  marking "copy of a run bound again" "" ["let part = &v[1_u64..3_u64];", "let kept = part;", "set part = &v[0_u64..1_u64];",
    "set kept^[0_u64] = 9_u64;", "let a = part^[0_u64];"] 5 [("a", [5], 1)],
  marking "run between a match's binders" DeclaredPlaces.choiceDecl ["let m = Taken(amount: 1_u64, spare: 3_u64);", "let part = match m {",
    "  Missing() => {", "    give &v[0_u64..1_u64];", "  }", "  Taken(amount: a, spare: b) => {", "    give &v[a..b];", "  }", "}",
    "set part^[0_u64] = 9_u64;"] 3]

#eval report "what runs keep" keeps

/-! ## Calls over runs -/

private def fillDecl := fnText "fill(part: &[u64], n: u64) -> made: u64 writes(part)"
  ["if n == 0_u64 {", "  return 0_u64;", "}", "set part^[0_u64] = n;", "let k = n -wrap 1_u64;", "return fill(part: &part^[1_u64..n], n: k);"]
private def testDecl := fnText "test(part: &[u64]) -> made: Bool reads(part)" ["return part^[0_u64] == 9_u64;"]
private def pickDecl := DeclaredPlaces.choiceDecl ++ fnText "pick(part: &[u64]) -> made: Choice reads(part)"
  ["let a = part^[0_u64];", "return Taken(amount: a, spare: 2_u64);"]
private def nine := [ones, "set v[1_u64] = 9_u64;"]

private def calls : List Trial := [
  plain "recursion over runs" fillDecl [ones, "let x = fill(part: &v[0_u64..3_u64], n: 3_u64);", "let a = v[0_u64];", "let b = v[1_u64];",
    "let c = v[2_u64];"] [("x", [1], 0), ("a", [2], 3), ("b", [3], 2), ("c", [4], 1)],
  plain "two runs, one read and one written" (fnText "copy(old: &[u64], fresh: &[u64]) -> made: u64 reads(old), writes(fresh)"
      ["set fresh^[0_u64] = old^[0_u64];", "return fresh^[1_u64];"])
    [ones, "set v[0_u64] = 7_u64;", "let x = copy(old: &v[0_u64..1_u64], fresh: &v[1_u64..3_u64]);", "let e = v[1_u64];", "let o = v[0_u64];",
     "let u = v[2_u64];"] [("x", [2], 1), ("e", [3], 7), ("o", [4], 7), ("u", [5], 1)] [([4], "e", 1)],
  plain "run read by a call an assignment takes" peekDecl (nine ++ ["let x = 0_u64;", "set x = peek(part: &v[1_u64..3_u64]);", "let y = x;"]) [("y", [4], 9)],
  plain "run read by a call that replaces an element" peekDecl (nine ++ ["set v[0_u64] = peek(part: &v[1_u64..3_u64]);", "let y = v[0_u64];"]) [("y", [3], 9)],
  plain "run read by a call a delivery takes" peekDecl (nine ++ ["let x = if 1_u64 == 1_u64 {", "  give peek(part: &v[1_u64..3_u64]);", "} else {",
    "  give 1_u64;", "}", "let y = x;"]) [("y", [3], 9)],
  plain "run read by a condition's call" testDecl (nine ++ ["let x = 0_u64;", "if test(part: &v[1_u64..3_u64]) {", "  set x = 4_u64;", "}", "let y = x;"])
    [("y", [4], 4)],
  plain "run read by a match's call" pickDecl (nine ++ ["let x = 0_u64;", "match pick(part: &v[1_u64..3_u64]) {", "  Missing() => {", "  }",
    "  Taken(amount: a, spare: b) => {", "    set x = a;", "  }", "}", "let y = x;"]) [("y", [4], 9)],
  plain "part of a received run read by a returned call" (peekDecl ++ fnText "second(part: &[u64]) -> made: u64 reads(part)"
      ["return peek(part: &part^[1_u64..2_u64]);"]) (nine ++ ["let y = second(part: &v[0_u64..3_u64]);"]) [("y", [2], 9)],
  plain "part of a received run in each turn of a loop" (fnText "count(part: &[u64]) -> made: u64 writes(part)"
      ["for (i in 0_u64..3_u64) {", "  let one = &part^[i..3_u64];", "  set one^[0_u64] = i;", "}", "return part^[2_u64];"])
    [ones, "let x = count(part: &v[0_u64..3_u64]);", "let a = v[0_u64];", "let b = v[1_u64];", "let c = v[2_u64];"]
    [("x", [1], 2), ("a", [2], 0), ("b", [3], 1), ("c", [4], 2)],
  marking "part of a run beside a move of its endpoint's owner"
    (DeclaredPlaces.purseDecl ++ fnText "take(part: &[u64], item: Token) -> made: u64 writes(part)" ["set part^[0_u64] = item.number;", "return item.mark;"])
    ["let t = Token(number: 9_u64, mark: 4_u64);", "let p = Purse(count: 1_u64, token: move t);", "let part = &v[0_u64..3_u64];",
     "let x = take(part: &part^[p.count..3_u64], item: move p.token);"] 4 [("x", [4], 4)]]

#eval report "calls over runs" calls

/-! ## A reference parameter bound again [REF-1] -/

private def parameters : List Trial := [
  plain "plain parameter bound again" (fnText "through(a: &u64, b: &u64) -> made: u64 reads(a), writes(b)"
      ["let old = a^;", "set a = b;", "set a^ = 9_u64;", "return a^;"])
    ["let c = 1_u64;", "let n = 2_u64;", "let x = through(a: &c, b: &n);", "let e = n;", "let o = c;"] [("x", [2], 9), ("e", [3], 9), ("o", [4], 1)],
  marking "run parameter bound to a part of itself" (fnText "after(part: &[u64]) -> made: u64 writes(part)"
      ["set part = &part^[1_u64..3_u64];", "set part^[0_u64] = 9_u64;", "return part^[0_u64];"])
    ["let x = after(part: &v[0_u64..3_u64]);"] 1 [("x", [1], 9)]]

#eval report "parameters bound again" parameters

/-! ## Control -/

/-- The code that takes a part of a run as if it were a part of the array. -/
private def ofTheArray (tree : Tree) : SrcCode (sourceStateSettingOf (typeDeclsOf tree)) :=
  let flat : Act (sourceStateSettingOf (typeDeclsOf tree)) → Option (Act (sourceStateSettingOf (typeDeclsOf tree)))
    | .formRange n l r p ty (.interval mode lo hi (some _)) e => some (.formRange n l r p ty (.interval mode lo hi none) e)
    | a => some a
  let c := changed tree flat
  { c with arrivals := c.arrivals.map fun (key, es) => (key, es.map fun e =>
      { e with formed := e.formed.map fun run => { run with input := (run.input.1, run.input.2.filterMap flat) } }) }

#guard (treeOf (program "" ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let part = &v[1_u64..3_u64];", "  let rest = &part^[0_u64..1_u64];",
    "  let x = 0_u64;"])).any fun tree =>
  (runProblems tree (symOf tree)).isEmpty && !(runProblems tree (ofTheArray tree)).isEmpty

end DeclaredPlaces.RunReferencesTesting
