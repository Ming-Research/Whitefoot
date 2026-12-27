import Fixtures.DeclaredPlaces

/-!
# More runs through references to a part, value initializers and destructurings (#1756)

Programs beside those of `PartEdges.lean`, each where two of these forms meet,
or where one meets a loop, a parameter or a changed subscript. Each run is
compared with its symbolic code at every step, and each point's transfer is
checked to be formed in the states before it and to go on (`codeProblems`).
What a run holds is read off the specification: a reference keeps the subscript it was
formed at and a join keeps every path [REF-1], a write changes the place it
reaches alone [STATE-3], a call writes what its row names through each argument
[CALL-6, EFF-5], a delivery binds the nearest value initializer [GIVE-1], and a
destructuring of a part ends the whole owner [OWN-13, WIN-3].
-/

namespace DeclaredPlaces.PartEdgesTesting

open Kernel Fixture

/-- A program, the values bindings of `main` hold in its run, each by its name
and its statement, and values the state at a statement must not derive, as the
place held them only before a write. -/
private structure Trial where
  what : String
  text : String
  holds : List (String × SPos × Int) := []
  stale : List (SPos × String × Int) := []
  /-- Points of `main` whose state must have the root of a binding in scope. -/
  rooted : List (SPos × String × SPos) := []

/-- Whether the state at a point of `main` has the root of a binding. -/
private def hasRoot (text : String) (pos : SPos) (x : String) (at_ : SPos) : Bool :=
  (treeOf text).any fun tree =>
    ((Kernel.statesOf (symOf tree) srcDerives).lookup { fn := "main", pos }).any fun st => (st.rootVer (binderName x at_)).isSome

private def Trial.failures (t : Trial) : List String :=
  problems t.what t.text ++ unfinished t.what t.text ++
    (t.holds.filterMap fun (x, pos, n) =>
      if endHolds t.text x pos n then none else some s!"{t.what}: {x} never holds {n}") ++
    (t.stale.filterMap fun (pos, x, n) =>
      if (derivedValues t.text pos x [n]).isEmpty then none else some s!"{t.what}: the state at {pos} derives {x} = {n}") ++
    t.rooted.filterMap fun (pos, x, at_) =>
      if hasRoot t.text pos x at_ then none else some s!"{t.what}: the state at {pos} has no root of {x}"

private def pair := "  let p = Pair(left: 1_u64, right: 2_u64);"
private def taken := "  let m = Taken(amount: 1_u64, spare: 2_u64);"
private def array := "  let v = array_filled::<u64, 3>(value: 1_u64);"

private def bumpDecl := "fn bump(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 3_u64;\n}\n\n"
private def bothDecl := "fn both(a: &u64, b: &u64) -> made: u64 writes(a), writes(b) {\n  set a^ = 8_u64;\n  set b^ = 9_u64;\n  return 3_u64;\n}\n\n"
private def fixDecl := "fn fix(slot: &Pair) -> made: u64 writes(slot.left) {\n  set slot^.left = 9_u64;\n  return 3_u64;\n}\n\n"
private def touchDecl := "fn touch(slot: &u64) -> made: Bool writes(slot) {\n  set slot^ = 9_u64;\n  return 3_u64 <= 4_u64;\n}\n\n"

private def spendDecl := purseDecl ++ "fn spend(token: Token) -> made: u64 pure {\n  let Token(number: n, ..) = move token;\n  return n;\n}\n\n"
private def rowDecl := "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n"

/-- `x` refers to `p.left` where `k` is 3 and to `p.right` elsewhere. -/
private def either (k : Nat) : List String := [pair, s!"  let k = {k}_u64;", "  let x = if k == 3_u64 {", "    give &p.left;",
  "  } else {", "    give &p.right;", "  }"]

private def twice (body : List String) : List String := ["  for (i in 0_u64..2_u64) {"] ++ body.map ("  " ++ ·) ++ ["  }"]

private def arms (head : String) (missing found : List String) : List String :=
  ["  " ++ head ++ " {", "    Missing() => {"] ++ missing ++ ["    }", "    Taken(amount: a, spare: b) => {"] ++ found ++ ["    }", "  }"]

private def ends (e o : Int) (at_ : Nat) : List (String × SPos × Int) := [("e", [at_], e), ("o", [at_ + 1], o)]
private def reads := ["  let e = p.left;", "  let o = p.right;", "  let g = o;"]

/-! ## References with several paths [REF-1, STATE-3] -/

private def severalPaths : List Trial :=
  ([(3, 9, 2, "left"), (4, 1, 9, "right")] : List (Nat × Int × Int × String)).flatMap (fun (k, e, o, side) => [
    { what := s!"set through a delivered reference in a loop, {side}", holds := ends e o 4
      text := program pairDecl (either k ++ twice ["  set x^ = 9_u64;"] ++ reads) },
    { what := s!"call through a delivered reference in a loop, {side}", holds := ends e o 4
      text := program (pairDecl ++ bumpDecl) (either k ++ twice ["  bump(slot: x);"] ++ reads) },
    { what := s!"call through a reference delivered in the loop, {side}", holds := ends e o 3
      text := program (pairDecl ++ bumpDecl) ([pair, s!"  let k = {k}_u64;"] ++
        twice ["  let x = if k == 3_u64 {", "    give &p.left;", "  } else {", "    give &p.right;", "  }", "  bump(slot: x);"] ++ reads) },
    { what := s!"reference copied from a delivered one, {side}", holds := ends e o 5
      text := program pairDecl (either k ++ ["  let q = &x^;", "  set q^ = 9_u64;"] ++ reads) },
    { what := s!"reference delivered by a nested initializer, {side}", holds := ends e o 4
      text := program (pairDecl ++ bumpDecl) ([pair, s!"  let k = {k}_u64;", "  let x = if k <= 4_u64 {", "    let y = if k == 3_u64 {",
        "      give &p.left;", "    } else {", "      give &p.right;", "    }", "    give y;", "  } else {", "    give &p.left;", "  }",
        "  bump(slot: x);"] ++ reads) },
    { what := s!"reference rebound in a branch, {side}", holds := ends e o 5
      text := program (pairDecl ++ bumpDecl) ([pair, s!"  let k = {k}_u64;", "  let x = &p.left;", "  if k == 4_u64 {",
        "    set x = &p.right;", "  }", "  bump(slot: x);"] ++ reads) },
    { what := s!"update through a delivered reference, {side}", holds := ends (if k == 3 then 2 else 1) (if k == 3 then 2 else 3) 4
      text := program (pairDecl ++ "fn raised(old: u64) -> made: u64 pure {\n  return old +wrap 1_u64;\n}\n\n")
        (either k ++ ["  set x^ = raised(old: x^);"] ++ reads) }]) ++
  [ { what := "call through a delivered reference to one of two roots", holds := [("e", [4], 1), ("o", [5], 9)], stale := [([6], "o", 2)]
      text := program bumpDecl ["  let c = 1_u64;", "  let n = 2_u64;", "  let x = if c == 3_u64 {", "    give &c;", "  } else {",
        "    give &n;", "  }", "  bump(slot: x);", "  let e = c;", "  let o = n;", "  let g = o;"] },
    { what := "match below a delivered reference", holds := [("e", [5], 2), ("o", [6], 9)], stale := [([7], "o", 5)]
      text := program (choiceDecl ++ bumpDecl) ([taken, "  let n = Taken(amount: 5_u64, spare: 6_u64);", "  let k = 4_u64;",
        "  let x = if k == 4_u64 {", "    give &n;", "  } else {", "    give &m;", "  }"] ++ arms "match x^" [] ["      bump(slot: a);"] ++
        ["  let e = m.Taken.spare;", "  let o = n.Taken.amount;", "  let g = o;"]) },
    { what := "write through an unknown reference past an owner that ended", holds := ends 9 2 6
      text := program (pairDecl ++ purseDecl) (["  let s = make_purse(first: 6_u64);"] ++ either 3 ++
        ["  let Purse(count: c, ..) = move s;"] ++ twice ["  set x^ = 9_u64;"] ++ reads) } ]

/-- References formed again at each iteration before their use, or beside one
the loop rebinds, and one below a reference to a part at a subscript that
changes after it is formed [REF-1]. -/
private def formedAgain : List Trial := ["set ^ = 9_u64;", "bump(slot: );"].flatMap fun form =>
  let write := fun (x : String) => "  " ++ (if form == "bump(slot: );" then s!"bump(slot: {x});" else s!"set {x}^ = 9_u64;")
  let decls := pairDecl ++ bumpDecl
  [ { what := s!"reference rebound in a loop before its use, {form}", holds := ends 1 9 3
      text := program decls ([pair, "  let x = &p.left;"] ++ twice ["  set x = &p.right;", write "x"] ++ reads) },
    { what := s!"reference declared and rebound in a loop's body, {form}", holds := ends 8 9 2
      text := program decls ([pair] ++ twice ["  let x = &p.left;", "  set x^ = 8_u64;", "  set x = &p.right;", write "x"] ++ reads) },
    { what := s!"reference beside one the loop rebinds, {form}", holds := ends 9 2 4
      text := program decls ([pair, "  let x = &p.left;", "  let y = &p.left;"] ++ twice ["  set x = &p.right;", write "y"] ++ reads) },
    { what := s!"reference rebound in a loop and again after it, {form}", holds := ends 9 2 5
      text := program decls ([pair, "  let x = &p.right;"] ++ twice ["  set x = &p.right;"] ++ ["  set x = &p.left;", write "x"] ++ reads) },
    { what := s!"element below a reference to a field, its subscript changed, {form}", holds := [("e", [7], 9), ("o", [8], 1), ("u", [9], 5)]
      text := program (rowDecl ++ bumpDecl) ["  let z = array_filled::<u64, 3>(value: 1_u64);", "  let r = Row(used: 5_u64, cells: z);",
        "  let i = 1_u64;", "  let h = &r.cells;", "  let q = &h^[i];", "  set i = 2_u64;", write "q", "  let e = r.cells[1_u64];",
        "  let o = r.cells[2_u64];", "  let u = r.used;"] } ]

/-- References the loop rebinds after their use, so that the header's own
value has both the place they enter with and the place an iteration gives
them: two paths, two roots, one shape at two subscripts, and paths of two
lengths, which the header describes by their common prefix [REF-1, STATE-5]. -/
private def reboundInLoop : List Trial := ([true, false].flatMap fun call =>
  let write := if call then "  bump(slot: x);" else "  set x^ = 9_u64;"
  let named := fun (what : String) => what ++ (if call then ", called" else ", written")
  let decls := pairDecl ++ rowDecl ++ bumpDecl
  let row := ["  let z = array_filled::<u64, 3>(value: 1_u64);", "  let r = Row(used: 5_u64, cells: z);"]
  let ofRow := ["  let e = r.used;", "  let o = r.cells[1_u64];", "  let u = r.cells[2_u64];", "  let g = o;"]
  [ { what := named "reference rebound to another field", holds := ends 9 9 3, stale := [([5], "o", 2)]
      text := program decls ([pair, "  let x = &p.left;"] ++ twice [write, "  set x = &p.right;"] ++ reads) },
    { what := named "reference rebound to another field, used after the loop", holds := ends 1 9 4, stale := [([6], "o", 2)]
      text := program decls ([pair, "  let x = &p.left;"] ++ twice ["  set x = &p.right;"] ++ [write] ++ reads) },
    { what := named "reference rebound before its use and back after it", holds := ends 1 9 3, stale := [([5], "o", 2)]
      text := program decls ([pair, "  let x = &p.left;"] ++ twice ["  set x = &p.right;", write, "  set x = &p.left;"] ++ reads) },
    { what := named "reference rebound on a branch before its use and back after it", holds := ends 9 9 3, stale := [([5], "o", 2)]
      text := program decls ([pair, "  let x = &p.left;"] ++
        twice ["  if i == 0_u64 {", "    set x = &p.right;", "  }", write, "  set x = &p.left;"] ++ reads) },
    { what := named "reference rebound to another root", holds := [("e", [4], 9), ("o", [5], 9), ("c", [6], 7)], stale := [([7], "o", 2)]
      text := program decls (["  let a = 1_u64;", "  let b = 2_u64;", "  let x = &a;"] ++ twice [write, "  set x = &b;"] ++
        ["  let e = a;", "  let o = b;", "  let c = 7_u64;", "  let g = o;"]) },
    { what := named "reference rebound to the iteration's element", holds := [("e", [3], 9), ("o", [4], 1)]
      text := program decls ([array, "  let x = &v[2_u64];"] ++ twice [write, "  set x = &v[i];"] ++
        ["  let e = v[0_u64];", "  let o = v[1_u64];"]) },
    { what := named "reference rebound from a field to an element", holds := [("e", [4], 9), ("o", [5], 9), ("u", [6], 1)]
      text := program decls (row ++ ["  let x = &r.used;"] ++ twice [write, "  set x = &r.cells[1_u64];"] ++ ofRow) },
    { what := named "reference below one rebound from a pair to a pair", holds := [("e", [4], 9), ("o", [5], 2), ("c", [6], 9), ("d", [7], 6)]
      text := program decls ([pair, "  let q = Pair(left: 5_u64, right: 6_u64);", "  let h = &p;"] ++
        twice (["  let x = &h^.left;", write, "  set h = &q;"]) ++
        ["  let e = p.left;", "  let o = p.right;", "  let c = q.left;", "  let d = q.right;"]) } ]) ++
  [ { what := "reference rebound to another field, read", holds := [("s", [1], 2), ("e", [4], 2)]
      text := program pairDecl ([pair, "  let s = 0_u64;", "  let x = &p.left;"] ++ twice ["  set s = x^;", "  set x = &p.right;"] ++
        ["  let e = s;"]) } ]

/-! ## What a call writes [CALL-6, EFF-5] -/

private def calls : List Trial := [
  { what := "call writing two fields", holds := ends 8 9 2, stale := [([4], "o", 2)]
    text := program (pairDecl ++ bothDecl) ([pair, "  both(a: &p.left, b: &p.right);"] ++ reads) },
  { what := "call writing two fields, the later first", holds := ends 9 8 2
    text := program (pairDecl ++ bothDecl) ([pair, "  both(a: &p.right, b: &p.left);"] ++ reads) },
  { what := "call writing a field and another root", holds := ends 1 8 3 ++ [("z", [5], 9)]
    text := program (pairDecl ++ bothDecl) [pair, "  let c = 5_u64;", "  both(a: &p.right, b: &c);", "  let e = p.left;", "  let o = p.right;",
      "  let z = c;"] },
  { what := "call writing through a delivered reference and beside it", holds := ends 1 8 5 ++ [("z", [7], 9)]
    text := program (pairDecl ++ bothDecl) (["  let c = 5_u64;"] ++ either 4 ++ ["  both(a: x, b: &c);", "  let e = p.left;",
      "  let o = p.right;", "  let z = c;"]) },
  { what := "call whose row names a field", holds := ends 9 2 2, stale := [([3], "e", 1)]
    text := program (pairDecl ++ fixDecl) ([pair, "  fix(slot: &p);"] ++ reads) },
  { what := "call whose row names two fields", holds := ends 9 8 2, stale := [([3], "e", 1), ([4], "o", 2)]
    text := program (pairDecl ++ "fn mend(slot: &Pair) -> made: u64 writes(slot.left), writes(slot.right) {\n" ++
      "  set slot^.left = 9_u64;\n  set slot^.right = 8_u64;\n  return 3_u64;\n}\n\n") ([pair, "  mend(slot: &p);"] ++ reads) },
  { what := "call whose row names a field, through a delivered reference", holds := ends 1 2 4 ++ [("z", [6], 9), ("w", [7], 6)]
    text := program (pairDecl ++ fixDecl) [pair, "  let q = Pair(left: 5_u64, right: 6_u64);", "  let r = if p.left == 3_u64 {",
      "    give &p;", "  } else {", "    give &q;", "  }", "  fix(slot: r);", "  let e = p.left;", "  let o = p.right;",
      "  let z = q.left;", "  let w = q.right;"] },
  { what := "call writing an element whose subscript changed", holds := [("e", [5], 9), ("o", [6], 1)], stale := [([6], "e", 1)]
    text := program bumpDecl [array, "  let i = 1_u64;", "  let h = &v[i];", "  set i = 2_u64;", "  bump(slot: h);", "  let e = v[1_u64];",
      "  let o = v[2_u64];"] },
  { what := "call writing an element whose subscript changes in the loop", holds := [("e", [4], 9), ("o", [5], 1)]
    text := program bumpDecl ([array, "  let j = 1_u64;", "  let h = &v[j];"] ++ twice ["  set j = 2_u64;", "  bump(slot: h);"] ++
      ["  let e = v[1_u64];", "  let o = v[2_u64];"]) },
  { what := "call writing the element of each iteration", holds := [("e", [2], 9), ("o", [3], 1)]
    text := program bumpDecl ([array] ++ twice ["  bump(slot: &v[i]);"] ++ ["  let e = v[1_u64];", "  let o = v[2_u64];"]) },
  { what := "condition's call writing a field", holds := ends 9 2 3 ++ [("y", [2], 6)]
    text := program (pairDecl ++ touchDecl) ([pair, "  let x = if touch(slot: &p.left) {", "    give 6_u64;", "  } else {",
      "    give 7_u64;", "  }", "  let y = x;"] ++ reads) },
  { what := "delivered call writing a field", holds := ends 9 2 3
    text := program (pairDecl ++ bumpDecl) ([pair, "  let k = 3_u64;", "  let x = if k == 3_u64 {", "    give bump(slot: &p.left);",
      "  } else {", "    give 7_u64;", "  }"] ++ reads) },
  { what := "delivered call writing a field at a loop's end", holds := ends 9 2 3
    text := program (pairDecl ++ bumpDecl) ([pair, "  let k = 3_u64;"] ++ twice ["  let x = if k == 3_u64 {",
      "    give bump(slot: &p.left);", "  } else {", "    give 7_u64;", "  }"] ++ reads) },
  { what := "call at the end of a loop left by a break", holds := ends 9 2 2
    text := program (pairDecl ++ bumpDecl) ([pair, "  loop {", "    if p.left == 9_u64 {", "      break;", "    }",
      "    bump(slot: &p.left);", "  }"] ++ reads) },
  { what := "callee passing on a part of its parameter", holds := ends 9 2 2
    text := program (pairDecl ++ bumpDecl ++ "fn outer(slot: &Pair) -> made: u64 writes(slot) {\n" ++
      "  let h = &slot^.left;\n  bump(slot: h);\n  let x = slot^.left;\n  return x;\n}\n\n") ([pair, "  outer(slot: &p);"] ++ reads) },
  { what := "callee matching below its parameter and passing on a binder", holds := [("e", [2], 1), ("o", [3], 9)]
    text := program (choiceDecl ++ bumpDecl ++ "fn outer(slot: &Choice) -> made: u64 writes(slot) {\n" ++
      "  let x = match slot^ {\n    Missing() => {\n      give 1_u64;\n    }\n    Taken(amount: a, spare: b) => {\n" ++
      "      give bump(slot: b);\n    }\n  }\n  return x;\n}\n\n")
      [taken, "  outer(slot: &m);", "  let e = m.Taken.amount;", "  let o = m.Taken.spare;"] }]

/-! ## Deliveries [GIVE-1] -/

private def spent := ["  let x = if k == 3_u64 {", "    let s = make_purse(first: 6_u64);", "    give spend(token: move s.token);", "  } else {",
  "    give 7_u64;", "  }"]

private def deliveries : List Trial := [
  { what := "delivery from a loop inside a branch", holds := [("y", [2], 6)]
    text := program "" ["  let k = 3_u64;", "  let x = if k == 3_u64 {", "    loop {", "      let w = 6_u64;", "      give w;", "    }",
      "  } else {", "    give 7_u64;", "  }", "  let y = x;"] },
  { what := "delivery from the second iteration of a loop inside a branch", holds := [("y", [2], 1)]
    text := program "" ["  let k = 0_u64;", "  let x = if k == 0_u64 {", "    loop {", "      if k == 1_u64 {", "        give k;", "      }",
      "      set k = 1_u64;", "    }", "  } else {", "    give 7_u64;", "  }", "  let y = x;"] },
  { what := "delivered call from an arm with binders, the only one that delivers", holds := [("y", [2], 3), ("o", [3], 9)]
    rooted := [([2], "x", [1]), ([3], "x", [1])]
    text := program (choiceDecl ++ bumpDecl) ([taken] ++ arms "let x = match &m" ["      return std::process::exit_status(code: 0_u8);"]
      ["      give bump(slot: b);"] ++ ["  let y = x;", "  let o = m.Taken.spare;"]) },
  { what := "delivered call from a branch with a binding, beside a delivered value", holds := [("y", [3], 3)], rooted := [([3], "x", [2])]
    text := program (pairDecl ++ bumpDecl) [pair, "  let k = 3_u64;", "  let x = if k == 3_u64 {", "    let h = &p.left;",
      "    give bump(slot: h);", "  } else {", "    give 7_u64;", "  }", "  let y = x;"] },
  { what := "values delivered at a loop's end", holds := [("e", [1], 1)]
    text := program "" (twice ["  let x = if i == 0_u64 {", "    give 5_u64;", "  } else {", "    give 7_u64;", "  }"] ++ ["  let e = 1_u64;"]) },
  { what := "delivered pure call at a loop's end, the other branch leaving", holds := [("e", [1], 1)]
    text := program pairDecl (twice ["  let x = if i == 0_u64 {", "    give make_pair(first: i);", "  } else {", "    break;", "  }"] ++
      ["  let e = 1_u64;"]) },
  { what := "chain whose second condition is a call that writes", holds := [("y", [2], 6)] ++ ends 9 2 3
    text := program (pairDecl ++ touchDecl) ([pair, "  let x = if p.left == 5_u64 {", "    give 5_u64;",
      "  } else if touch(slot: &p.left) {", "    give 6_u64;", "  } else {", "    give 7_u64;", "  }", "  let y = x;"] ++ reads) },
  { what := "initializer inside a branch of an initializer's chain", holds := [("y", [2], 4)]
    text := program "" ["  let k = 3_u64;", "  let x = if k == 1_u64 {", "    give 5_u64;", "  } else if k == 3_u64 {",
      "    let w = if k == 3_u64 {", "      give 4_u64;", "    } else {", "      give 6_u64;", "    }", "    give w;", "  } else {",
      "    give 7_u64;", "  }", "  let y = x;"] },
  { what := "integer match delivering", holds := [("y", [2], 6)]
    text := program "" ["  let k = 1_u64;", "  let x = match k {", "    0_u64 => {", "      give 5_u64;", "    }", "    1_u64 => {",
      "      give 6_u64;", "    }", "    else => {", "      give 7_u64;", "    }", "  }", "  let y = x;"] },
  { what := "one name initialized in each iteration", holds := [("e", [2], 1)]
    text := program "" (["  let k = 0_u64;"] ++ twice ["  let x = if i == 0_u64 {", "    give 5_u64;", "  } else {", "    give i;", "  }",
      "  set k = x;"] ++ ["  let e = k;"]) },
  { what := "construction delivered and matched", holds := [("y", [3], 4)]
    text := program choiceDecl (["  let k = 3_u64;", "  let m = if k == 3_u64 {", "    give Taken(amount: k, spare: 4_u64);", "  } else {",
      "    give Missing();", "  }"] ++ arms "let x = match m" ["      give 1_u64;"] ["      give b;"] ++ ["  let y = x;"]) },
  { what := "branch that returns", holds := [("y", [2], 7)]
    text := program "" ["  let k = 3_u64;", "  let x = if k == 1_u64 {", "    return std::process::exit_status(code: 0_u8);", "  } else {",
      "    give 7_u64;", "  }", "  let y = x;"] },
  { what := "delivered call taking a part, from a branch with a binding", holds := [("y", [2], 6)], rooted := [([2], "x", [1])]
    text := program spendDecl (["  let k = 3_u64;"] ++ spent ++ ["  let y = x;"]) },
  { what := "delivered call taking a part, at a loop's end", holds := [("e", [2], 1)]
    text := program spendDecl (["  let k = 3_u64;"] ++ twice spent ++ ["  let e = 1_u64;"]) },
  { what := "part delivered from a branch with a binding", holds := [("n", [2], 6)], rooted := [([2], "t", [1])]
    text := program purseDecl ["  let k = 3_u64;", "  let t = if k == 3_u64 {", "    let s = make_purse(first: 6_u64);", "    give move s.token;",
      "  } else {", "    give Token(number: 1_u64, mark: 1_u64);", "  }", "  let n = t.number;"] },
  { what := "part taken apart in a branch, its field delivered", holds := [("y", [2], 6)], rooted := [([2], "x", [1])]
    text := program purseDecl ["  let k = 3_u64;", "  let x = if k == 3_u64 {", "    let s = make_purse(first: 6_u64);",
      "    let Token(number: n, ..) = move s.token;", "    give n;", "  } else {", "    give 7_u64;", "  }", "  let y = x;"] },
  { what := "delivered call leaving a loop, its initializer last in another", holds := ends 9 2 3
    text := program (pairDecl ++ bumpDecl) ([pair, "  let k = 3_u64;"] ++ twice ["  let x = if k == 3_u64 {", "    loop {", "      let h = &p.left;",
      "      give bump(slot: h);", "    }", "  } else {", "    give 7_u64;", "  }"] ++ reads) }]

/-! ## Destructurings [OWN-13, WIN-3] -/

private def purse := "  let s = make_purse(first: 6_u64);"

private def destructured : List Trial := [
  { what := "binding taken apart with no field named", holds := [("e", [2], 1)]
    text := program purseDecl [purse, "  let Purse(..) = move s;", "  let e = 1_u64;"] },
  { what := "copy taken apart, then its source written", holds := [("x", [3], 1), ("y", [4], 9)]
    text := program pairDecl [pair, "  let Pair(left: a, right: b) = p;", "  set p.left = 9_u64;", "  let x = a;", "  let y = p.left;"] },
  { what := "copy taken apart through a delivered reference", holds := [("x", [5], 5), ("y", [6], 6)]
    text := program pairDecl [pair, "  let q = Pair(left: 5_u64, right: 6_u64);", "  let k = 4_u64;", "  let r = if k == 3_u64 {",
      "    give &p;", "  } else {", "    give &q;", "  }", "  let Pair(left: a, right: b) = r^;", "  let x = a;", "  let y = b;"] },
  { what := "copy payload taken apart through a match's binder", holds := [("e", [3], 3)]
    text := program (choiceDecl ++ pairDecl ++ deepDecl) ["  let d = deepen(count: 6_u64);", "  let k = 0_u64;", "  match &d {",
      "    Flat() => {", "    }", "    Nested(inner: c, pair: q) => {", "      let Pair(left: a, right: b) = q^;", "      set k = b;",
      "    }", "  }", "  let e = k;"] },
  { what := "owner taken apart and made again in a loop", holds := [("e", [3], 1), ("n", [4], 1)]
    text := program purseDecl ([purse, "  let k = 0_u64;"] ++ twice ["  let Token(number: n, ..) = move s.token;", "  set k = i;",
      "  set s = make_purse(first: i);"] ++ ["  let e = k;", "  let n = s.token.number;"]) },
  { what := "part taken apart last in a branch", holds := [("e", [2], 1)]
    text := program purseDecl ["  let k = 1_u64;", "  if k == 1_u64 {", "    let s = make_purse(first: 6_u64);",
      "    let Token(number: n, mark: m) = move s.token;", "  }", "  let e = k;"] },
  { what := "parameter taken apart", holds := [("y", [2], 14)]
    text := program (purseDecl ++ "fn total(purse: Purse) -> made: u64 pure {\n  let Purse(count: c, token: t) = move purse;\n" ++
      "  let Token(number: n, ..) = move t;\n  return c +wrap n;\n}\n\n") [purse, "  let x = total(purse: move s);", "  let y = x;"] },
  { what := "part moved to a place behind a reference to a part", holds := [("e", [4], 6), ("c", [5], 8)]
    text := program purseDecl [purse, "  let t = make_purse(first: 5_u64);", "  let h = &t.token;", "  set h^ = move s.token;",
      "  let e = t.token.number;", "  let c = t.count;"] }]

private def report (what : String) (ts : List Trial) : IO Unit := do
  let bad := ts.flatMap Trial.failures
  unless bad.isEmpty do throw (IO.userError (what ++ ":\n" ++ "\n".intercalate bad))

#eval report "references with several paths" severalPaths
#eval report "references formed again" formedAgain
#eval report "references rebound in a loop" reboundInLoop
#eval report "what a call writes" calls
#eval report "deliveries" deliveries
#eval report "destructurings" destructured

-- The check of the premises sees a binding of a value no act made.
#guard (treeOf (program pairDecl [pair, "  let e = p.left;"])).any fun tree =>
  let c := changed tree fun
    | .declare x r v ver => some (.declare x r (if x == "e" then "absent" else v) ver)
    | a => some a
  let states := Kernel.statesOf c srcDerives
  !(c.premiseProblems srcDerives fun q => states.lookup q).1.isEmpty

/-! ## Deliveries and atomic blocks [GIVE-1]

A delivery inside an atomic block to an initializer in that block has its edge.
One that leaves the block has its edge too, to the atomic statement's
completion. The setting has no shared objects, so these read the
delivery's own edges; `Fixtures/LeavingAtomic.lean` runs such deliveries. -/

private def edgesTo (text : String) (pos : SPos) : Option (List (SPos × Nat)) := do
  let tree ← treeOf text
  let src := readSource tree
  let d := typeDeclsOf tree
  let f ← src.fn? "main"
  return (symEdgesOf params (sourceParams src (fnInfos tree src d) d) src f { fn := "main", pos }).map
    fun e => (e.dst.pos, e.dst.phase)

#guard edgesTo (program "" ["  let c = 1_u64;", "  atomic s = &c {", "    let x = if c == 1_u64 {", "      give 5_u64;", "    } else {",
  "      give 6_u64;", "    }", "    let y = x;", "  }"]) [1, 0, 0, 0, 0] == some [([1, 0, 1], 0)]
#guard edgesTo (program "" ["  let c = 1_u64;", "  let x = if c == 1_u64 {", "    atomic s = &c {", "      give 5_u64;", "    }",
  "  } else {", "    give 6_u64;", "  }"]) [1, 0, 0, 0, 0] == some [([1, 0, 0, 0, 0], 12)]

end DeclaredPlaces.PartEdgesTesting
