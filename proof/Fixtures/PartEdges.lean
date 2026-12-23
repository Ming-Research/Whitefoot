import Fixtures.DeclaredPlaces
import Whitefoot.StateAcceptance

/-!
# Runs through references to a part, value initializers and destructurings (#1756)

Each program's run is compared with its symbolic code at every step: an
arrival over no edge, or a root whose content differs from its version's, is
a problem (`DeclaredPlaces.problems`), so a sibling the state loses is one too.
The stand-in derivation reads no value past a write beside it (`readTerm`), so
no trial asks it for a sibling's value. What a run should hold, and what the
state at a point should derive, is read off the draft: a write through a
reference changes the place it refers to and keeps the rest of its owner
[STATE-3], a delivery binds the nearest value initializer [GIVE-1], a
consumed part ends its whole owner [WIN-3], and a call's write gives the
place a value of its own [CALL-6, STATE-3].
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

end DeclaredPlaces.PartEdges
