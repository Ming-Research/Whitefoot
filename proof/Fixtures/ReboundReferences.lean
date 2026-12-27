import Fixtures.DeclaredPlaces
import Whitefoot.StateAcceptance

/-!
# References a loop rebinds, beside aliases, parts, runs and other loops

Programs beside `reboundInLoop` of `PartEdgesTesting.lean`. Each run is
compared with its symbolic code at every step, each transfer is formed, and
each header's settled summary describes what every input brings
(`codeProblems`). What a run holds and which old value a state must not
derive are read off the specification: a write changes the place the reference has
in that iteration [STATE-3], an alias or a part keeps the place it was formed
with [REF-1], and a header knows a reference by one shape for each root, or
by the common prefix of several [REF-1, STATE-5]. The last section alters
the settled headers and asks that the comparison reports it.
-/

namespace DeclaredPlaces.ReboundReferences

open Kernel Fixture

private structure Trial where
  what : String
  text : String
  holds : List (String × SPos × Int)
  /-- Values the state at a statement must not derive for a binding. -/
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

private def lines (body : List String) : List String := body.map ("  " ++ ·)
private def twice (body : List String) (i : String := "i") : List String :=
  [s!"for ({i} in 0_u64..2_u64) \{"] ++ lines body ++ ["}"]
private def ends (e o : Int) (at_ : Nat) : List (String × SPos × Int) := [("e", [at_], e), ("o", [at_ + 1], o)]

private def pair := "let p = Pair(left: 1_u64, right: 2_u64);"
private def ones := "let v = array_filled::<u64, 3>(value: 1_u64);"
private def reads := ["let e = p.left;", "let o = p.right;", "let g = o;"]
private def elements := ["let e = v[1_u64];", "let o = v[0_u64];", "let u = v[2_u64];", "let g = u;"]

private def boxDecl := pairDecl ++ "struct Box {\n  pair: Pair;\n}\n\nstruct Shelf {\n  pair: Pair;\n  box: Box;\n}\n\n"
private def box := ["let c = Pair(left: 1_u64, right: 2_u64);", "let d = Pair(left: 5_u64, right: 6_u64);", "let b = Box(pair: d);",
  "let s = Shelf(pair: c, box: b);"]
private def twoDecl := "struct Two {\n  front: Array<u64, 3>;\n  back: Array<u64, 3>;\n}\n\n"
private def two := ["let y = array_filled::<u64, 3>(value: 1_u64);", "let z = array_filled::<u64, 3>(value: 1_u64);",
  "let t = Two(front: y, back: z);"]
private def rowDecl := "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n"
private def row := ["let z = array_filled::<u64, 3>(value: 1_u64);", "let r = Row(used: 5_u64, cells: z);"]

private def sideDecl := "enum Side {\n  One(foo: u64);\n  Two(left: u64);\n}\n\n"
private def bagDecl := pairDecl ++ "struct Other {\n  foo: u64;\n}\n\nenum Kind {\n  A(g: Other);\n  B(h: Pair);\n}\n\n" ++
  "struct Bag {\n  first: Pair;\n  second: Pair;\n  kind: Kind;\n}\n\n"
private def bag := ["let c = Pair(left: 1_u64, right: 2_u64);", "let d = Pair(left: 3_u64, right: 4_u64);", "let f = Other(foo: 1_u64);",
  "let a = A(g: f);", "let s = Bag(first: c, second: d, kind: a);", "let q = Pair(left: 5_u64, right: 6_u64);", "let b = B(h: q);",
  "let k = 0_u64;", "let x = &s.first;"]
private def readsKind := ["match &s.kind {", "  A(g: y) => {", "    set k = y^.foo;", "  }", "  B(h: z) => {", "    set k = z^.left;", "  }", "}",
  "let e = k;"]

/-! ## The programs -/

private def otherVariant := ["let m = One(foo: 1_u64);", "let k = 0_u64;"] ++
  twice ["match &m {", "  One(foo: c) => {", "  }", "  Two(left: d) => {", "    set d^ = 9_u64;", "  }", "}"] ++
  ["match &m {", "  One(foo: c) => {", "    set k = c^;", "  }", "  Two(left: d) => {", "    set k = d^;", "  }", "}", "let e = k;"]

private def places : List Trial := [
  { what := "alias of a rebound reference, used after another rebinding", holds := ends 9 9 3, stale := [([5], "o", 2)]
    text := program pairDecl (lines ([pair, "let x = &p.left;"] ++ twice ["let q = x;", "set x = &p.right;", "set q^ = 9_u64;"] ++ reads)) },
  { what := "reference rebound in the inner of two loops", holds := ends 9 9 3, stale := [([5], "o", 2)]
    text := program pairDecl (lines ([pair, "let x = &p.left;"] ++
      twice (twice ["set x^ = 9_u64;", "set x = &p.right;"] "j") ++ reads)) },
  { what := "reference rebound in the outer of two loops, used in the inner", holds := ends 9 9 3, stale := [([5], "o", 2)]
    text := program pairDecl (lines ([pair, "let x = &p.left;"] ++
      twice (twice ["set x^ = 9_u64;"] "j" ++ ["set x = &p.right;"]) ++ reads)) },
  { what := "reference rebound to another root in each of two loops", stale := [([7], "o", 2)]
    holds := [("e", [5], 9), ("o", [6], 9), ("u", [7], 3)]
    text := program "" (lines (["let a = 1_u64;", "let b = 2_u64;", "let c = 3_u64;", "let x = &a;"] ++
      twice (twice ["set x^ = 9_u64;", "set x = &b;"] "j" ++ ["set x = &a;"]) ++ ["let e = a;", "let o = b;", "let u = c;"])) },
  { what := "loop left by a break after a rebinding", holds := ends 1 9 5, stale := [([7], "o", 2)]
    text := program pairDecl (lines ([pair, "let k = 0_u64;", "let x = &p.left;", "loop {", "  if k == 1_u64 {", "    break;", "  }",
      "  set x = &p.right;", "  set k = 1_u64;", "}", "set x^ = 9_u64;"] ++ reads)) },
  { what := "reference rebound on one branch, written after the loop", holds := ends 1 9 4, stale := [([6], "o", 2)]
    text := program pairDecl (lines ([pair, "let x = &p.left;"] ++ twice ["if i == 0_u64 {", "  set x = &p.right;", "}"] ++
      ["set x^ = 9_u64;"] ++ reads)) },
  { what := "two rebound references to one place, written in turn", holds := ("a", [6], 6) :: ends 1 6 7
    stale := [([7], "a", 5), ([9], "o", 5), ([9], "o", 2)]
    text := program pairDecl (lines ([pair, "let x = &p.left;", "let y = &p.left;"] ++
      twice ["set x = &p.right;", "set y = &p.right;"] ++ ["set x^ = 5_u64;", "set y^ = 6_u64;", "let a = x^;"] ++ reads)) },
  { what := "two references with one prefix, written in turn", holds := [("a", [7], 6), ("e", [8], 5), ("o", [9], 6)]
    stale := [([8], "a", 5), ([10], "o", 5)]
    text := program rowDecl (lines (row ++ ["let x = &r.used;", "let y = &r.used;"] ++
      twice ["set x = &r.cells[1_u64];", "set y = &r.cells[1_u64];"] ++
      ["set x^ = 5_u64;", "set y^ = 6_u64;", "let a = x^;", "let e = r.used;", "let o = r.cells[1_u64];", "let g = o;"])) },
  { what := "field of a pair known by a prefix", stale := [([9], "f", 5)]
    holds := [("e", [6], 9), ("o", [7], 2), ("f", [8], 9), ("h", [9], 6)]
    text := program boxDecl (lines (box ++ ["let x = &s.pair;"] ++
      twice ["let q = &x^.left;", "set q^ = 9_u64;", "set x = &s.box.pair;"] ++
      ["let e = s.pair.left;", "let o = s.pair.right;", "let f = s.box.pair.left;", "let h = s.box.pair.right;"])) },
  { what := "field written below a pair known by a prefix", stale := [([9], "f", 5)]
    holds := [("e", [6], 9), ("o", [7], 2), ("f", [8], 9), ("h", [9], 6)]
    text := program boxDecl (lines (box ++ ["let x = &s.pair;"] ++
      twice ["set x^.left = 9_u64;", "set x = &s.box.pair;"] ++
      ["let e = s.pair.left;", "let o = s.pair.right;", "let f = s.box.pair.left;", "let h = s.box.pair.right;"])) },
  { what := "write through the variant an enum does not hold", holds := [("e", [4], 1)]
    text := program sideDecl (lines otherVariant) },
  { what := "field written below a prefix of an enum that holds another variant", holds := [("e", [11], 1)]
    text := program bagDecl (lines (bag ++ twice ["set x^.left = 9_u64;", "set x = &s.second;"] ++ readsKind)) },
  { what := "enum replaced in a loop that writes a field below a prefix of it", holds := [("e", [11], 5)]
    text := program bagDecl (lines (bag ++ twice ["set x^.left = 9_u64;", "set s.kind = b;", "set x = &s.second;"] ++ readsKind)) } ]

private def runs : List Trial := [
  { what := "run rebound to another interval", holds := ends 9 9 3 ++ [("u", [5], 1)], stale := [([4], "e", 1), ([5], "o", 1)]
    text := program "" (lines ([ones, "let part = &v[0_u64..1_u64];"] ++
      twice ["set part^[0_u64] = 9_u64;", "set part = &v[1_u64..3_u64];"] ++ elements)) },
  { what := "run rebound to a slice of itself", holds := ends 9 9 3 ++ [("u", [5], 1)], stale := [([4], "e", 1), ([5], "o", 1)]
    text := program "" (lines ([ones, "let part = &v[0_u64..3_u64];"] ++
      twice ["set part^[0_u64] = 9_u64;", "if i == 0_u64 {", "  set part = &part^[1_u64..3_u64];", "}"] ++ elements)) },
  { what := "run rebound to a slice of itself, then sliced", holds := ends 1 1 5 ++ [("u", [7], 9)], stale := [([8], "u", 1)]
    text := program "" (lines ([ones, "let part = &v[0_u64..3_u64];"] ++
      twice ["if i == 0_u64 {", "  set part = &part^[1_u64..3_u64];", "}"] ++
      ["let rest = &part^[1_u64..2_u64];", "set rest^[0_u64] = 9_u64;"] ++ elements)) },
  { what := "run rebound to a run in another field, then sliced", stale := [([9], "o", 1), ([10], "u", 1)]
    holds := [("e", [7], 9), ("o", [8], 9), ("u", [9], 8), ("w", [10], 1)]
    text := program twoDecl (lines (two ++ ["let part = &t.front[0_u64..2_u64];"] ++
      twice ["set part^[0_u64] = 9_u64;", "set part = &t.back[1_u64..3_u64];"] ++
      ["let rest = &part^[1_u64..2_u64];", "set rest^[0_u64] = 8_u64;", "let e = t.front[0_u64];", "let o = t.back[1_u64];",
       "let u = t.back[2_u64];", "let w = t.front[1_u64];"])) },
  { what := "element of a run carried round a loop", holds := ends 9 9 4 ++ [("u", [6], 1)], stale := [([5], "e", 1), ([6], "o", 1)]
    text := program "" (lines ([ones, "let part = &v[0_u64..3_u64];", "let x = &part^[0_u64];"] ++
      twice ["set x^ = 9_u64;", "set x = &part^[1_u64];"] ++ elements)) },
  { what := "element of a rebound run", holds := ends 9 9 3 ++ [("u", [5], 1)], stale := [([4], "e", 1), ([5], "o", 1)]
    text := program "" (lines ([ones, "let part = &v[0_u64..1_u64];"] ++
      twice ["let x = &part^[0_u64];", "set part = &v[1_u64..3_u64];", "set x^ = 9_u64;"] ++ elements)) } ]

#eval report "references a loop rebinds" places
#eval report "runs a loop rebinds" runs

/-! ## A reference to a binding of the loop's body

It is invalid after the binding leaves scope [REF-1]: no header describes it,
and the write through it is not formed. -/

private def unformed (text : String) : Bool :=
  (treeOf text).any fun tree =>
    let c := symOf tree
    !(unformedSteps c srcDerives (Kernel.statesOf c srcDerives)).isEmpty

private def outward (rebinding : List String) : List String :=
  ["let a = 1_u64;", "let x = &a;"] ++ twice rebinding ++ ["set x^ = 9_u64;", "let e = a;"]
#guard unformed (program "" (lines (outward ["let t = 2_u64;", "set x = &t;"])))
#guard unformed (program "" (lines (outward ["set x^ = 3_u64;", "let t = 2_u64;", "set x = &t;"])))
#guard !unformed (program "" (lines (outward ["let t = 2_u64;", "set x = &a;"])))

/-! ## The settled summaries [REF-1] -/

/-- The locations of the holder declared at `at_` at the header of the loop
at `pos`. -/
private def summary (text : String) (pos : SPos) (x : String) (at_ : SPos) : Option (List HeaderLoc) :=
  (treeOf text).bind fun tree =>
    match SymCode.into (symOf tree) { fn := "main", pos, tag := "header" } with
    | .header _ _ h => h.summaries.lookup (binderName x at_)
    | _ => none

private def field (f : String) : ShapeStep := .place (.field f)
private def anyIndex : ShapeStep := .place (.index "*")

private def swapped (decls : String) (made : List String) (first second : String) : String :=
  program decls (lines (made ++ [s!"let x = &{first};"] ++ twice ["set x^ = 9_u64;", s!"set x = &{second};"]))

-- Two fields, and a field and a deeper element: the prefix they share.
#guard summary (swapped pairDecl [pair] "p.left" "p.right") [2] "x" [1] == some [{ root := binderName "p" [0], steps := [], cover := true }]
#guard summary (swapped rowDecl row "r.used" "r.cells[1_u64]") [3] "x" [2] ==
  some [{ root := binderName "r" [1], steps := [], cover := true }]
#guard summary (swapped boxDecl box "s.box.pair.left" "s.box.pair.right") [5] "x" [4] ==
  some [{ root := binderName "s" [3], steps := [field "box", field "pair"], cover := true }]
-- One shape at two subscripts is one shape.
#guard summary (swapped "" [ones] "v[2_u64]" "v[i]") [2] "x" [1] == some [{ root := binderName "v" [0], steps := [anyIndex] }]
-- Two roots have a shape each.
#guard summary (swapped "" ["let a = 1_u64;", "let b = 2_u64;"] "a" "b") [3] "x" [2] ==
  some [{ root := binderName "a" [0], steps := [] }, { root := binderName "b" [1], steps := [] }]
-- Two runs of one array have one shape, a slice of a run another.
#guard summary (program "" (lines ([ones, "let x = &v[0_u64..1_u64];"] ++ twice ["set x = &v[1_u64..3_u64];"]))) [2] "x" [1] ==
  some [{ root := binderName "v" [0], steps := [.run .range], mode := some .contiguous }]
#guard summary (program "" (lines ([ones, "let x = &v[0_u64..3_u64];"] ++ twice ["set x = &x^[0_u64..1_u64];"]))) [2] "x" [1] ==
  some [{ root := binderName "v" [0], steps := [.run .range], cover := true, mode := some .contiguous }]
-- What an inner loop rebinds reaches the header of the outer one.
#guard [[2], [2, 0, 0]].all fun pos =>
  summary (program pairDecl (lines ([pair, "let x = &p.left;"] ++ twice (twice ["set x^ = 9_u64;", "set x = &p.right;"] "j")))) pos "x" [1] ==
    some [{ root := binderName "p" [0], steps := [], cover := true }]
-- A holder whose rebinding names a body's binding has none.
#guard summary (program "" (lines (outward ["let t = 2_u64;", "set x = &t;"]))) [2] "x" [1] == none

-- A write below an element of a run names the elements at any subscript and
-- the field below them, so another field of the elements keeps its fact; one
-- below a prefix names the field under any value the prefix covers [STATE-5].
private def elementOfRun : HeaderLoc := { root := "v", steps := [.run .range, anyIndex] }
#guard elementOfRun.changed { path := [.field "left"] } == some ("v", { path := [.index "*", .field "left"] })
-- A call that writes a whole run changes its elements alone.
#guard ({ root := "v", steps := [.run .range], mode := some .contiguous } : HeaderLoc).changed { path := [] } ==
  some ("v", { path := [.index "*"] })
private def belowRun : HeaderLoc := { elementOfRun with cover := true }
#guard belowRun.changed { path := [.field "left"] } == some ("v", { above := some [.index "*"], path := [.field "left"] })
-- A write of all the reference may refer to changes all the prefix covers.
#guard belowRun.changed { path := [] } == some ("v", { path := [.index "*"] })
#guard belowRun.changed { path := [], selection := .measure "cap" } ==
  some ("v", { above := some [.index "*"], path := [], word := some "cap" })
-- What a run below a prefix refers to is its elements, and what a reference to
-- a field below one refers to is that field's.
#guard ({ belowRun with mode := some .contiguous } : HeaderLoc).changed { path := [] } ==
  some ("v", { above := some [.index "*"], path := [.index "*"] })
#guard ({ belowRun with suffix := [.place (.field "cells")], mode := some .contiguous } : HeaderLoc).changed { path := [] } ==
  some ("v", { above := some [.index "*"], path := [.field "cells", .index "*"] })
#guard ({ belowRun with suffix := [.place (.field "pair")] } : HeaderLoc).changed { path := [.field "left"] } ==
  some ("v", { above := some [.index "*"], path := [.field "pair", .field "left"] })
-- A holder's description at a header has no steps after its tail [REF-1].
#guard joinLoc [] { belowRun with suffix := [.place (.field "pair")] } == [belowRun]

/-! ## A field written below a prefix [STATE-5]

The reference may be at any path below the prefix, so the write changes the
field of that name at any depth and nothing else: the header keeps the
entering value of every other part. -/

private def shelf (n : Nat → Int) : Owned :=
  let u := fun k => some (Owned.int 64 false (n k))
  let two := fun a b => some (Owned.agg false 0 (Parts.ofList [a, b]))
  .agg false 0 (Parts.ofList [two (u 0) (u 1), some (.agg false 0 (Parts.ofList [two (u 2) (u 3)]))])

/-- What the header of the loop at `pos` holds in a root of the type named
`ty`, where the entering value is `o` and the header's own is `own`. -/
private def atLoop (text : String) (pos : SPos) (root ty : String) (o own : Owned) : Option Owned :=
  (treeOf text).bind fun tree =>
    match SymCode.into (symOf tree) { fn := "main", pos, tag := "header" } with
    | .header _ _ h => some (headerOverlay (sourceStateSettingOf (typeDeclsOf tree)) false o own (.named [ty])
        ((h.writes.filter (·.1 == root)).map (·.2)))
    | _ => none

private def atPrefix (text : String) (pos : SPos) : Option Owned :=
  atLoop text pos (binderName "s" [3]) "Shelf" (shelf fun k => [1, 2, 5, 6].getD k 0) (shelf fun _ => 7)

private def belowPrefix (write : String) (first second : String := "s.pair") : String :=
  program boxDecl (lines (box ++ [s!"let x = &{first};"] ++ twice [write, s!"set x = &{second};"] ++
    ["let e = s.pair.left;", "let o = s.pair.right;", "let g = o;"]))

private def leaves (w : Option Owned) : List Int :=
  [[0, 0], [0, 1], [1, 0, 0], [1, 0, 1]].map fun q => match w.bind (·.at? q) with
    | some (.int _ _ z) => z
    | _ => -1

-- The write lies below the reference, or the reference is to the field.
#eval show IO Unit from do
  let direct := belowPrefix "set x^.left = 9_u64;" "s.pair" "s.box.pair"
  let part := program boxDecl (lines (box ++ ["let x = &s.pair;"] ++
    twice ["let q = &x^.left;", "set q^ = 9_u64;", "set x = &s.box.pair;"] ++ ["let o = s.pair.right;", "let g = o;"]))
  let plain := belowPrefix "set x^.left = 9_u64;" "s.pair" "s.pair"
  let seen := [direct, part, plain].map fun t => leaves (atPrefix t [5])
  unless seen == [[7, 2, 7, 6], [7, 2, 7, 6], [7, 2, 5, 6]] do
    throw (IO.userError s!"a field written below a prefix: the headers hold {seen}")

-- A write through one variant keeps what is read through the other.
private def side (tag : Nat) (n : Int) : Owned := .agg false tag (Parts.ofList [some (.int 64 false n)])
private def sideAt (o own : Owned) : Option Owned :=
  atLoop (program sideDecl (lines otherVariant)) [2] (binderName "m" [0]) "Side" o own
#guard sideAt (side 0 1) (side 0 7) == some (side 0 1)
#guard sideAt (side 1 1) (side 1 7) == some (side 1 7)

/-! ## What the comparison refuses -/

/-- The code whose headers are as `info` gives them and whose edges make the
acts `act` gives. -/
private def altered (tree : Tree) (info : HeaderInfo → HeaderInfo)
    (act : Act (sourceStateSettingOf (typeDeclsOf tree)) → Act (sourceStateSettingOf (typeDeclsOf tree)) := id) :
    SrcCode (sourceStateSettingOf (typeDeclsOf tree)) :=
  let c := symOf tree
  { c with
    table := c.table.map fun (q, i) => (q, match i with
      | .step p acts => .step p (acts.map act)
      | .header e acts h => .header e (acts.map act) (info h)
      | i => i)
    nexts := c.nexts.map fun (q, inputs) => (q, inputs.map fun (p, acts) => (p, acts.map act))
    arrivals := c.arrivals.map fun (key, es) => (key, es.map fun e =>
      { e with passes := e.passes.map fun (h, (q, first), p, acts) =>
        (info h, (q, first.map act), p, acts.map act) }) }

/-- The run agrees with the settled headers and not with the altered ones. -/
private def refused (text : String) (info : HeaderInfo → HeaderInfo) : Bool :=
  (treeOf text).any fun tree =>
    (runProblems tree (altered tree id)).isEmpty && !(runProblems tree (altered tree info)).isEmpty

private def onSummaries (f : List HeaderLoc → List HeaderLoc) (h : HeaderInfo) : HeaderInfo :=
  { h with summaries := h.summaries.map fun (r, ls) => (r, f ls) }

private def fields := program pairDecl (lines ([pair, "let x = &p.left;"] ++ twice ["set x^ = 9_u64;", "set x = &p.right;"] ++ reads))
private def roots := program "" (lines (["let a = 1_u64;", "let b = 2_u64;", "let x = &a;"] ++ twice ["set x^ = 9_u64;", "set x = &b;"] ++
  ["let e = a;", "let o = b;"]))
private def thereAndBack := program pairDecl (lines ([pair, "let x = &p.left;"] ++
  twice ["set x = &p.right;", "set x^ = 9_u64;", "set x = &p.left;"] ++ reads))

-- A root dropped from a summary.
#guard refused roots (onSummaries (·.take 1))
-- A prefix one step too long: the run reports the reference outside it, and
-- the check of the headers' inputs the location it leaves out.
#guard refused fields (onSummaries (·.map fun l => { l with steps := [field "left"] }))
#guard (treeOf fields).any fun tree =>
  let gaps := fun c => summaryGaps c fun q => (Kernel.statesOf c srcDerives).lookup q
  (gaps (altered tree id)).isEmpty &&
    !(gaps (altered tree (onSummaries (·.map fun l => { l with steps := [field "left"] })))).isEmpty
-- The write through the saved reference left out of the header's writes.
#guard refused fields fun h => { h with writes := h.writes.filter (·.1 != binderName "p" [0]) }
-- The write below the prefix listed without the unknown part between the two,
-- and with another field after it.
#guard refused (belowPrefix "set x^.left = 9_u64;" "s.pair" "s.box.pair") fun h =>
  { h with writes := h.writes.map fun (r, c) => (r, (c.above.map fun R => { path := R ++ c.path }).getD c) }
#guard refused (belowPrefix "set x^.left = 9_u64;" "s.pair" "s.box.pair") fun h =>
  { h with writes := h.writes.map fun (r, c) => (r, if c.above.isSome then { c with path := [.field "right"] } else c) }
-- The write's place taken from what the header says of the reference, which
-- the iteration has rebound before the write.
#guard (treeOf thereAndBack).any fun tree =>
  match SymCode.into (symOf tree) { fn := "main", pos := [2], tag := "header" } with
  | .header _ _ h => h.summaries.lookup (binderName "x" [1]) == some [{ root := binderName "p" [0], steps := [field "left"] }]
  | _ => false
#guard refused thereAndBack fun h =>
  { h with writes := h.writes.map fun (r, c) => (r, if r == binderName "p" [0] then { path := [.field "left"] } else c) }

-- Summaries that still grow in the last round allowed: with no written step
-- the bound leaves one round, and the program needs two.
#guard (treeOf fields).any fun tree =>
  let c := Kernel.srcCode params (declaredParams tree none) (readSource tree) fun _ => 0
  (symOf tree).unsettled.isEmpty && !(summaryGaps c fun q => (Kernel.statesOf c srcDerives).lookup q).isEmpty &&
    !c.unsettled.isEmpty

/-- The problems of a run whose next arrivals at the loop at `[2]` give the
header's choices the reference of the iteration that ends: the one the
header's own state holds, read before the header's values change. -/
private def withPrevious (tree : Tree) : List String :=
  let c := altered tree id
  let H : SPt := { fn := "main", pos := [2], tag := "header" }
  runProblems tree { c with arrivals := c.arrivals.map fun (key, es) =>
    (key, if key.1.pos == [2] && key.1.phase == 0 then es
      else es.map fun e => { e with passes := e.passes.map fun (h, entering, _) => (h, entering, H, []) }) }

-- The previous iteration's reference supplied. A loop that never takes its
-- rebinding has the same header and keeps its reference, so there it is the
-- right one.
#guard (treeOf fields).any fun tree => (runProblems tree (altered tree id)).isEmpty && !(withPrevious tree).isEmpty
#guard (treeOf (program pairDecl (lines ([pair, "let x = &p.left;"] ++
    twice ["set x^ = 9_u64;", "if i == 5_u64 {", "  set x = &p.right;", "}"] ++ reads)))).any fun tree =>
  (withPrevious tree).isEmpty

-- Another place below the same prefix, formed where the loop ends its body.
#guard (treeOf fields).any fun tree =>
  let c := altered tree id fun
    | .form n r [.field "right"] ty e => .form n r [.field "left"] ty e
    | a => a
  !(runProblems tree c).isEmpty

end DeclaredPlaces.ReboundReferences
