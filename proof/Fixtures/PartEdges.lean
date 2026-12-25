import Fixtures.DeclaredPlaces
import Whitefoot.StateAcceptance

/-!
# Runs through references to a part or a run, value initializers and destructurings (#1756)

Each program's run is compared with its symbolic code at every step: an
arrival over no edge, or a root whose content differs from its version's, is
a problem (`DeclaredPlaces.problems`), so a sibling the state loses is one too.
The stand-in derivation reads no value past a write beside it (`readTerm`), so
no trial asks it for a sibling's value. What a run should hold, and what the
state at a point should derive, is read off the draft: a write through a
reference changes the place it refers to and keeps the rest of its owner
[STATE-3], a delivery binds the nearest value initializer [GIVE-1], a
consumed part ends its whole owner [WIN-3], and a call's write gives the
place a value of its own [CALL-6, STATE-3], and a reference to a run names the
elements its endpoints select where it is formed, in order [REF-4].
-/

namespace DeclaredPlaces.PartEdges

open Kernel Fixture

/-- A program, the values bindings of `main` hold in its run, each by its
name and its statement, and values the state at a statement derives or must
not derive. -/
private structure Trial where
  what : String
  text : String
  holds : List (String × SPos × Int) := []
  derives : List (SPos × String × Int) := []
  underived : List (SPos × String × Int) := []

private def Trial.failures (t : Trial) : List String :=
  problems t.what t.text ++
    (t.holds.filterMap fun (x, pos, n) =>
      if endHolds t.text x pos n then none else some s!"{t.what}: {x} never holds {n}") ++
    (t.derives.filterMap fun (pos, x, n) =>
      if derivedValues t.text pos x [n] == [n] then none else some s!"{t.what}: the state at {pos} does not derive {x} = {n}") ++
    t.underived.filterMap fun (pos, x, n) =>
      if (derivedValues t.text pos x [n]).isEmpty then none else some s!"{t.what}: the state at {pos} derives {x} = {n}"

private def pair := "  let p = Pair(left: 1_u64, right: 2_u64);"
private def taken := "  let m = Taken(amount: 1_u64, spare: 2_u64);"

private def arms (scrutinee : String) (missing found : List String) (value := false) : List String :=
  [(if value then "  let x = match " else "  match ") ++ scrutinee ++ " {", "    Missing() => {"] ++ missing ++
    ["    }", "    Taken(amount: a, spare: b) => {"] ++ found ++ ["    }", "  }"]

/-! ## Writes through a reference to a part -/

private def addDecl := "fn raised(old: u64) -> made: u64 pure {\n  return old +wrap 1_u64;\n}\n\n"

private def partWrites : List Trial := [
  { what := "set through a reference to a field"
    text := program pairDecl [pair, "  let h = &p.left;", "  set h^ = 9_u64;", "  let e = p.left;", "  let o = p.right;", "  let g = e;"]
    holds := [("e", [3], 9), ("o", [4], 2)], derives := [([5], "e", 9)] },
  { what := "set through a copy of a reference to a field"
    text := program pairDecl [pair, "  let h = &p.left;", "  let q = h;", "  set q^ = 9_u64;", "  let e = p.left;", "  let g = e;"]
    holds := [("e", [4], 9)] },
  { what := "set through a match's binder"
    text := program choiceDecl ([taken, "  let r = &m;"] ++ arms "r^" [] ["      set a^ = 9_u64;"] ++
      ["  let e = m.Taken.amount;", "  let o = m.Taken.spare;", "  let g = e;"])
    holds := [("e", [3], 9), ("o", [4], 2)], underived := [([5], "e", 1)] },
  { what := "update through a match's binder"
    text := program (choiceDecl ++ addDecl) ([taken, "  let r = &m;"] ++ arms "r^" [] ["      set a^ = raised(old: a^);"] ++
      ["  let e = m.Taken.amount;", "  let g = e;"])
    holds := [("e", [3], 2)], underived := [([4], "e", 1)] },
  { what := "set through a reference to an element"
    text := program "" ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let i = 1_u64;", "  let h = &v[i];", "  set i = 2_u64;",
      "  set h^ = 9_u64;", "  let e = v[1_u64];", "  let o = v[2_u64];", "  let g = e;"]
    holds := [("e", [5], 9), ("o", [6], 1)] },
  { what := "set through a rebound reference"
    text := program "" ["  let c = 1_u64;", "  let n = 2_u64;", "  let r = &c;", "  set r = &n;", "  set r^ = 9_u64;", "  let e = n;", "  let o = c;"]
    holds := [("e", [5], 9), ("o", [6], 1)] }]

/-! ## Places below such a reference -/

private def frameDecl := "struct Frame {\n  choice: Choice;\n  pair: Pair;\n}\n\nstruct Shelf {\n  frame: Frame;\n  tag: u64;\n}\n\n"

private def shelf (body : List String) := program (choiceDecl ++ pairDecl ++ frameDecl)
  ([taken, pair, "  let f = Frame(choice: m, pair: p);", "  let s = Shelf(frame: f, tag: 5_u64);", "  let h = &s.frame;"] ++ body)

private def deeper : List Trial := [
  { what := "match below a reference to a field"
    text := shelf (["  let k = 0_u64;"] ++ arms "h^.choice" [] ["      set k = b^;"] ++ ["  let e = k;"])
    holds := [("e", [7], 2)] },
  { what := "match on a reference formed below a reference to a field"
    text := shelf (["  let k = 0_u64;"] ++ arms "&h^.choice" [] ["      set k = a^;"] ++ ["  let e = k;"])
    holds := [("e", [7], 1)] },
  { what := "reference formed below a reference to a field"
    text := shelf ["  let q = &h^.pair.right;", "  let x = q^;", "  set q^ = 9_u64;", "  let e = s.frame.pair.right;", "  let o = s.tag;"]
    holds := [("x", [6], 2), ("e", [8], 9), ("o", [9], 5)] },
  { what := "match below a match's binder"
    text := program (choiceDecl ++ pairDecl ++ frameDecl ++ "enum Nest {\n  Bare();\n  Full(frame: Frame, tag: u64);\n}\n\n")
      ([taken, pair, "  let f = Frame(choice: m, pair: p);", "  let n = Full(frame: f, tag: 5_u64);", "  let r = &n;", "  let k = 0_u64;",
        "  match r^ {", "    Bare() => {", "    }", "    Full(frame: c, tag: t) => {"] ++
        (arms "c^.choice" [] ["      set k = b^;"]).map ("    " ++ ·) ++ ["    }", "  }", "  let e = k;"])
    holds := [("e", [7], 2)] }]

/-! ## Value initializers [GIVE-1] -/

private def boundDecl := "fn small(x: u64) -> made: Bool pure {\n  return x <= 4_u64;\n}\n\n"

private def initializers : List Trial := [
  { what := "value match", text := program choiceDecl ([taken] ++ arms "m" ["      give 7_u64;"] ["      give b;"] true ++ ["  let y = x;"])
    holds := [("y", [2], 2)] },
  { what := "value match on a call's result"
    text := program choiceDecl (arms "choose(count: 6_u64)" ["      give 7_u64;"] ["      let z = a;", "      give z;"] true ++ ["  let y = x;"])
    holds := [("y", [1], 6)] },
  { what := "value match through a reference"
    text := program choiceDecl ([taken, "  let r = &m;"] ++ arms "r^" ["      give 7_u64;"] ["      give a^;"] true ++ ["  let y = x;"])
    holds := [("y", [3], 1)] },
  { what := "value match through a reference to a field"
    text := shelf (arms "h^.choice" ["      give 7_u64;"] ["      give b^;"] true ++ ["  let y = x;"]), holds := [("y", [6], 2)] },
  { what := "value conditional, both branches one value"
    text := program "" ["  let k = 3_u64;", "  let x = if k <= 4_u64 {", "    give 8_u64;", "  } else {", "    give 8_u64;", "  }", "  let y = x;",
      "  let z = y;"]
    holds := [("y", [2], 8)], derives := [([3], "y", 8)] },
  { what := "value conditional by a call, delivering calls"
    text := program (boundDecl ++ addDecl) ["  let x = if small(x: 3_u64) {", "    give raised(old: 5_u64);", "  } else {", "    give 8_u64;", "  }",
      "  let y = x;"], holds := [("y", [1], 6)] },
  { what := "chain of value conditionals"
    text := program "" ["  let k = 3_u64;", "  let x = if k == 1_u64 {", "    give 5_u64;", "  } else if k == 3_u64 {", "    give 6_u64;",
      "  } else {", "    give 7_u64;", "  }", "  let y = x;"], holds := [("y", [2], 6)] },
  { what := "delivery inside a conditional of a branch"
    text := program "" ["  let k = 3_u64;", "  let x = if k <= 4_u64 {", "    let w = 1_u64;", "    if k == 3_u64 {", "      give 6_u64;", "    }",
      "    give w;", "  } else {", "    give 7_u64;", "  }", "  let y = x;"], holds := [("y", [2], 6)] },
  { what := "initializer inside an arm of another"
    text := program choiceDecl ([taken] ++ arms "m" ["      give 7_u64;"] ["      let w = if a == 1_u64 {", "        give 4_u64;", "      } else {",
      "        give 5_u64;", "      }", "      give w;"] true ++ ["  let y = x;"]), holds := [("y", [2], 4)] },
  { what := "initializer last in a loop, one arm leaving"
    text := program choiceDecl ([taken, "  let k = 0_u64;", "  loop {"] ++
      (arms "m" ["      break;"] ["      set k = b;", "      set m = Missing();", "      give a;"] true).map ("  " ++ ·) ++ ["  }", "  let y = k;"])
    holds := [("y", [3], 2)] },
  { what := "references delivered and written through"
    text := program pairDecl [pair, "  let k = 3_u64;", "  let x = if k == 3_u64 {", "    give &p.left;", "  } else {", "    give &p.right;", "  }",
      "  set x^ = 9_u64;", "  let e = p.left;", "  let o = p.right;"], holds := [("e", [4], 9), ("o", [5], 2)] },
  { what := "part delivered"
    text := program purseDecl ["  let s = make_purse(first: 6_u64);", "  let k = 0_u64;", "  let t = if k == 0_u64 {", "    give move s.token;",
      "  } else {", "    give Token(number: 1_u64, mark: 1_u64);", "  }", "  let n = t.number;"], holds := [("n", [3], 6)] },
  { what := "part moved to a value match"
    text := program folderDecl ["  let o = make_folder(first: 6_u64);", "  let x = match move o.ticket {", "    Blank() => {", "      give 1_u64;",
      "    }", "    Issued(serial: n, seat: w) => {", "      give n;", "    }", "  }", "  let y = x;"], holds := [("y", [2], 6)] }]

/-! ## Destructurings [OWN-13, WIN-3] -/

private def purse (body : List String) := program purseDecl ("  let s = make_purse(first: 6_u64);" :: body)

private def destructured : List Trial := [
  { what := "part taken apart", text := purse ["  let Token(number: n, mark: m) = move s.token;", "  let x = n;", "  let y = m;"]
    holds := [("x", [2], 6), ("y", [3], 4)] },
  { what := "binding taken apart", text := purse ["  let Purse(count: c, token: t) = move s;", "  let x = c;", "  let y = t.number;"]
    holds := [("x", [2], 8), ("y", [3], 6)] },
  { what := "binding taken apart in part", text := purse ["  let Purse(count: c, ..) = move s;", "  let x = c;"], holds := [("x", [2], 8)] },
  { what := "copy taken apart", text := program pairDecl [pair, "  let Pair(left: a, right: b) = p;", "  let x = p.left;", "  let y = b;", "  let z = y;"]
    holds := [("x", [2], 1), ("y", [3], 2)], derives := [([4], "y", 2)] },
  { what := "copy taken apart through a reference to a field"
    text := shelf ["  let Pair(left: a, right: b) = h^.pair;", "  let y = b;"], holds := [("y", [6], 2)] }]

/-! ## Calls that write a part [CALL-6, STATE-3] -/

private def bumpDecl := "fn bump(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 3_u64;\n}\n\n"

/-- A call through a reference with two paths, the first taken at `k = 3`. -/
private def bumpEither (k : Nat) := program (pairDecl ++ bumpDecl) [pair, s!"  let k = {k}_u64;", "  let x = if k == 3_u64 {",
  "    give &p.left;", "  } else {", "    give &p.right;", "  }", "  bump(slot: x);", "  let e = p.left;", "  let o = p.right;"]

private def callWrites : List Trial := [
  { what := "call writing a field", text := program (pairDecl ++ bumpDecl) [pair, "  let x = bump(slot: &p.left);", "  let e = p.left;", "  let o = p.right;",
      "  let g = o;"], holds := [("e", [2], 9), ("o", [3], 2)], underived := [([4], "e", 1)] },
  { what := "call writing through a reference to a field"
    text := program (pairDecl ++ bumpDecl) [pair, "  let h = &p.left;", "  bump(slot: h);", "  let e = p.left;"], holds := [("e", [3], 9)] },
  { what := "call writing through a match's binder"
    text := program (choiceDecl ++ bumpDecl) ([taken, "  let r = &m;"] ++ arms "r^" [] ["      bump(slot: a);"] ++ ["  let e = m.Taken.amount;"])
    holds := [("e", [3], 9)] },
  { what := "call writing a part in a loop"
    text := program (pairDecl ++ bumpDecl) [pair, "  let h = &p.left;", "  for (i in 0_u64..2_u64) {", "    bump(slot: h);", "  }", "  let e = p.left;"]
    holds := [("e", [3], 9)] },
  { what := "call writing an element"
    text := program bumpDecl ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  let i = 1_u64;", "  bump(slot: &v[i]);", "  let e = v[1_u64];",
      "  let o = v[0_u64];"], holds := [("e", [3], 9), ("o", [4], 1)] },
  { what := "call writing through a rebound reference"
    text := program bumpDecl ["  let c = 1_u64;", "  let n = 2_u64;", "  let r = &c;", "  set r = &n;", "  bump(slot: r);", "  let e = n;", "  let o = c;"]
    holds := [("e", [5], 9), ("o", [6], 1)] },
  { what := "call writing through a delivered reference, to the first place", text := bumpEither 3
    holds := [("e", [4], 9), ("o", [5], 2)] },
  { what := "call writing through a delivered reference, to the second place", text := bumpEither 4
    holds := [("e", [4], 1), ("o", [5], 9)] },
  { what := "call whose result replaces another part"
    text := program (pairDecl ++ bumpDecl) [pair, "  set p.right = bump(slot: &p.left);", "  let e = p.left;", "  let o = p.right;"]
    holds := [("e", [2], 9), ("o", [3], 3)] }]

#eval show IO Unit from do
  let bad := (partWrites ++ deeper ++ initializers ++ destructured ++ callWrites).flatMap Trial.failures
  unless bad.isEmpty do throw (IO.userError ("part edges:\n" ++ "\n".intercalate bad))

/-! ## References to a run of elements [REF-4]

Element 0 of the run `v[1..3]` is `v[1]`. Each supported program also has an
edge at every point it reaches (`incompleteFlow`), and each call it makes a
usable continuation (`unformedCalls`). -/

private def ones := "  let v = array_filled::<u64, 3>(value: 1_u64);"

private def markDecl := "fn mark(part: &[u64]) -> made: u64 writes(part) {\n  set part^[0_u64] = 9_u64;\n  return 3_u64;\n}\n\n"
private def peekDecl := "fn peek(part: &[u64]) -> made: u64 reads(part) {\n  return part^[0_u64];\n}\n\n"
private def relayDecl := "fn relay(part: &[u64]) -> made: u64 writes(part) {\n  mark(part: part);\n  let x = part^[0_u64];\n  return x;\n}\n\n"
private def restDecl := "fn rest_of(part: &[u64]) -> made: u64 writes(part) {\n  let rest = &part^[1_u64..2_u64];\n" ++
  "  set rest^[0_u64] = 9_u64;\n  let x = rest^[0_u64];\n  return x;\n}\n\n"
private def takeDecl := purseDecl ++ "fn take(part: &[u64], item: Token) -> made: u64 writes(part) {\n" ++
  "  set part^[1_u64] = item.number;\n  return item.mark;\n}\n\n"

/-- The three elements read after a write of one, the first statement `n`. -/
private def elements := ["  let e = v[1_u64];", "  let o = v[0_u64];", "  let u = v[2_u64];", "  let g = u;"]
private def elementsHold (n : Nat) (e o u : Int) : List (String × SPos × Int) := [("e", [n], e), ("o", [n + 1], o), ("u", [n + 2], u)]

/-- `body` after the array of three ones, and its elements read: `v[1]` is 9
and the others stay 1, and the state after the write no longer has the 1. -/
private def marking (what decls : String) (body : List String) (statements : Nat) (holds : List (String × SPos × Int) := []) : Trial :=
  { what, text := program decls ([ones] ++ body ++ elements), holds := holds ++ elementsHold (statements + 1) 9 1 1,
    underived := [([statements + 2], "e", 1)] }

/-- `part` is `v[1..3]` where `k` is 3 and `v[0..2]` elsewhere. -/
private def eitherRun (k : Nat) := [ones, s!"  let k = {k}_u64;", "  let part = if k == 3_u64 {", "    give &v[1_u64..3_u64];", "  } else {",
  "    give &v[0_u64..2_u64];", "  }"]

private def resliced := ["  let rest = &part^[0_u64..1_u64];", "  set rest^[0_u64] = 9_u64;"]

private def runs : List Trial := [
  marking "run read and written" "" ["  let part = &v[1_u64..3_u64];", "  let a = part^[0_u64];", "  set part^[0_u64] = 9_u64;",
    "  let b = part^[0_u64];", "  let c = part^[1_u64];"] 5 [("a", [2], 1), ("b", [4], 9), ("c", [5], 1)],
  marking "run between bound endpoints that change" "" ["  let i = 1_u64;", "  let j = 3_u64;", "  let part = &v[i..j];", "  set i = 0_u64;",
    "  set j = 0_u64;", "  let k = 0_u64;", "  set part^[k] = 9_u64;"] 7,
  marking "run taken of a run" "" ["  let part = &v[0_u64..3_u64];", "  let rest = &part^[1_u64..3_u64];", "  set rest^[0_u64] = 9_u64;",
    "  let a = part^[1_u64];"] 4 [("a", [4], 9)],
  marking "run taken of a received run" restDecl ["  let x = rest_of(part: &v[0_u64..3_u64]);"] 1 [("x", [1], 9)],
  marking "run written by a call, where it is passed" markDecl ["  mark(part: &v[1_u64..3_u64]);"] 1,
  marking "run written by a call, through a binding" markDecl ["  let part = &v[1_u64..3_u64];", "  mark(part: part);",
    "  let a = part^[0_u64];"] 3 [("a", [3], 9)],
  marking "run passed on by a callee" (markDecl ++ relayDecl) ["  let x = relay(part: &v[1_u64..3_u64]);"] 1 [("x", [1], 9)],
  marking "run written in a counted loop" "" ["  let part = &v[1_u64..2_u64];", "  for (i in 0_u64..1_u64) {", "    set part^[i] = 9_u64;", "  }"] 2,
  marking "run written by a call in a loop" markDecl ["  let part = &v[1_u64..3_u64];", "  for (i in 0_u64..2_u64) {", "    mark(part: part);", "  }"] 2,
  marking "run formed in a loop" markDecl ["  for (i in 0_u64..2_u64) {", "    mark(part: &v[1_u64..3_u64]);", "  }"] 1,
  { what := "run read by a call", text := program peekDecl [ones, "  set v[1_u64] = 9_u64;", "  let x = peek(part: &v[1_u64..3_u64]);",
      "  let part = &v[2_u64..3_u64];", "  let y = peek(part: part);"], holds := [("x", [2], 9), ("y", [4], 1)] },
  { what := "delivered run, the first arm's", text := program "" (eitherRun 3 ++ ["  set part^[0_u64] = 9_u64;"] ++ elements)
    holds := elementsHold 4 9 1 1, underived := [([5], "e", 1)] },
  { what := "delivered run, the second arm's", text := program "" (eitherRun 4 ++ ["  set part^[0_u64] = 9_u64;"] ++ elements)
    holds := elementsHold 4 1 9 1, underived := [([6], "o", 1)] },
  { what := "run taken of a delivered run, the first arm's", text := program "" (eitherRun 3 ++ resliced ++ elements)
    holds := elementsHold 5 9 1 1, underived := [([6], "e", 1)] },
  { what := "run taken of a delivered run, the second arm's", text := program "" (eitherRun 4 ++ resliced ++ elements)
    holds := elementsHold 5 1 9 1, underived := [([7], "o", 1)] },
  marking "run taken of a run whose reference is bound again" "" (["  let part = &v[0_u64..2_u64];", "  set part = &v[1_u64..3_u64];"] ++ resliced) 4,
  marking "run taken of a run taken of a rebound one" "" ["  let part = &v[0_u64..2_u64];", "  set part = &v[0_u64..3_u64];",
    "  let rest = &part^[1_u64..3_u64];", "  let one = &rest^[0_u64..1_u64];", "  set one^[0_u64] = 9_u64;"] 5,
  marking "run formed beside a move of its endpoint's owner" takeDecl ["  let t = Token(number: 9_u64, mark: 4_u64);",
    "  let p = Purse(count: 2_u64, token: move t);", "  let x = take(part: &v[0_u64..p.count], item: move p.token);"] 3 [("x", [3], 4)]]

/-- The points of a program its code reaches and has no edge from. -/
private def stops (tree : Tree) (c : SrcCode (sourceStateSettingOf (typeDeclsOf tree))) : List SourcePt :=
  incompleteFlow params (readSource tree) c (Kernel.statesOf c srcDerives)

private def Trial.runFailures (t : Trial) : List String :=
  t.failures ++ match treeOf t.text with
    | none => []
    | some tree =>
      let c := symOf tree
      ((stops tree c).map fun p => s!"{t.what}: no edge at {p.pos}, phase {p.phase}") ++
        (unformedCalls c (Kernel.statesOf c srcDerives)).map fun (_, f) => s!"{t.what}: the call of {f} is not usable"

#eval show IO Unit from do
  let bad := runs.flatMap Trial.runFailures
  unless bad.isEmpty do throw (IO.userError ("runs of elements:\n" ++ "\n".intercalate bad))

/-! ### A run below a subscript

The code does not keep the offset the run lies below, and the run's own
reference value gives the place of a part of it.
The array of integers has no `cells`, so the places of this program, which
would not type, get their types here. -/

#guard (treeOf (program "" [ones, "  let i = 1_u64;", "  let part = &v[i].cells[0_u64..2_u64];", "  let rest = &part^[0_u64..1_u64];",
    "  let y = 0_u64;"])).any fun tree =>
  let src := readSource tree
  let d := typeDeclsOf tree
  let sp := sourceParams src (fnInfos tree src d) d
  let c := Kernel.srcCode params { sp with
    exprTy := fun f pos e =>
      match e.tokens.map (·.text) with
      | "&" :: _ => refTy (runTy (.int .u64))
      | ["part", "^"] => some (runTy (.int .u64))
      | ["v", "[", "i", "]", ".", "cells"] => some (.array .u64 3)
      | _ => sp.exprTy f pos e } src
  let at_ := stops tree c
  !at_.contains { fn := "main", pos := [2] } && !at_.contains { fn := "main", pos := [3] }

/-! ## What the comparison refuses -/

/-- The code whose arrivals record nothing of what a call wrote. -/
private def unrecorded (tree : Tree) : SrcCode (sourceStateSettingOf (typeDeclsOf tree)) :=
  let c := symOf tree
  { c with arrivals := c.arrivals.map fun (key, es) => (key, es.map fun e => { e with writes := [] }) }

/-- A run whose code is changed holds some content its state does not give. -/
private def differs (text : String) (code : (tree : Tree) → SrcCode (sourceStateSettingOf (typeDeclsOf tree))) : Bool :=
  (treeOf text).any fun tree => (runProblems tree (code tree)).any fun p => (p.splitOn "does not hold the content").length > 1

private def bumped := program (pairDecl ++ bumpDecl) [pair, "  let x = bump(slot: &p.left);", "  let e = p.left;"]
#guard differs bumped unrecorded
#guard differs (bumpEither 4) unrecorded
#guard (treeOf bumped).any fun tree =>
  let c := symOf tree
  let bare := unrecorded tree
  (unformedCalls c (Kernel.statesOf c srcDerives)).isEmpty &&
    unformedCalls bare (Kernel.statesOf bare srcDerives) == [({ fn := "main", pos := [1] }, "bump")]

-- A reference formed below another at the wrong field.
#guard differs (shelf ["  let q = &h^.pair.right;", "  let x = q^;"]) fun tree => changed tree fun
  | .refPart n r [.field "pair", .field "right"] ty => some (.refPart n r [.field "pair", .field "left"] ty)
  | a => some a

-- A destructuring that reads one field for the other.
#guard differs (program pairDecl [pair, "  let Pair(left: a, right: b) = p;", "  let y = b;"]) fun tree => changed tree fun
  | .read n r [.field "right"] => some (.read n r [.field "left"])
  | a => some a

/-- A code that takes each run between literal endpoints one element later, in
its states and in what its arrivals list. -/
private def takenLater (tree : Tree) : SrcCode (sourceStateSettingOf (typeDeclsOf tree)) :=
  let later : Act (sourceStateSettingOf (typeDeclsOf tree)) → Option (Act (sourceStateSettingOf (typeDeclsOf tree)))
    | .lit n (.int b s z) ty =>
      some (.lit n (.int b s (if n.endsWith " lower" || n.endsWith " upper" then z + 1 else z)) ty)
    | a => some a
  let c := changed tree later
  { c with arrivals := c.arrivals.map fun (key, es) => (key, es.map fun e =>
      { e with formed := e.formed.map fun run => { run with input := (run.input.1, run.input.2.filterMap later) } }) }

private def firstTwo := program markDecl [ones, "  let part = &v[0_u64..2_u64];", "  let x = 0_u64;"]
private def markedInline := program markDecl [ones, "  mark(part: &v[0_u64..2_u64]);", "  let x = 0_u64;"]
#guard differs firstTwo takenLater
#guard differs markedInline takenLater

/-- The machine with each element of the run that `part` holds one slot later. -/
private def storedLater (m : Machine SourcePt) : Machine SourcePt :=
  { m with store := { m.store with roots := m.store.roots.map fun (r, h) =>
      (r, match h with
        | .range b es keys => .range b (es.map fun q => { q with path := q.path.dropLast ++ [q.path.getLast?.getD 0 + 1] }) keys
        | h => h) } }
#guard (treeOf firstTwo).any fun tree =>
  (runProblems tree (symOf tree)).isEmpty &&
    (runProblems tree (symOf tree) (alter := storedLater)).any fun p => (p.splitOn "does not hold the content").length > 1

-- A call's write through a run, not recorded.
#guard differs markedInline unrecorded
#guard (treeOf markedInline).any fun tree =>
  let bare := unrecorded tree
  unformedCalls bare (Kernel.statesOf bare srcDerives) == [({ fn := "main", pos := [1] }, "mark")]

end DeclaredPlaces.PartEdges
