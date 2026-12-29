import Fixtures.PartEdges
import Fixtures.PartialWrites

/-!
# The places calls in a loop write, by the forms a reference takes (#1903)

A loop's header takes as changed each place a step of the loop may change, a
subscript standing for any offset [STATE-5], and nothing else keeps an entering
value less. Which place a call writes follows from how its reference was formed:
a borrow of a place, of a run of elements or of a part below another reference,
a copy of one, or a binder of a `match` [REF-1, REF-4, OWN-13]. Each program
below holds 1 at a place, writes it in a loop through one such form, and reads
it after the loop. The expected place is read off those rules, the machine's run
says that the place holds 9 afterwards, and the comparison of the run with its
states says that every state covers it. The last part resolves forms the
fixture's types cannot run.
-/

namespace PartialWritesTesting

open Kernel Fixture DeclaredPlaces

/-! ## Programs -/

private def decls :=
  "struct Pair {\n  left: u64;\n  right: u64;\n}\n\n" ++
  "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\nstruct Crate {\n  tag: u64;\n  row: Row;\n  pair: Pair;\n}\n\n" ++
  "enum Pack {\n  Bare();\n  Full(cells: Array<u64, 3>, tag: u64);\n}\n\nstruct Sack {\n  tag: u64;\n  pack: Pack;\n}\n\n" ++
  "fn mark(part: &[u64]) -> made: u64 writes(part) {\n  set part^[0_u64] = 9_u64;\n  return 3_u64;\n}\n\n" ++
  "fn bump(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 3_u64;\n}\n\n" ++
  "fn raise_left(pair: &Pair) -> made: u64 writes(pair.left) {\n  set pair^.left = 9_u64;\n  return 3_u64;\n}\n\n" ++
  "fn flag(slot: &u64) -> made: Bool writes(slot) {\n  set slot^ = 9_u64;\n  return slot^ <= 9_u64;\n}\n\n"

/-- A program that runs `before`, whose statements number `count`, then `body`
twice in a loop, and reads the place `read` after it. -/
private structure Loop where
  what : String
  before : List String
  body : List String
  count : Nat
  /-- The places the header lists, in any order. -/
  lists : List (String × List String)
  read : String
  bounds : String := "0_u64..2_u64"
  /-- The headers inside the loop that list the same places. -/
  inside : List SPos := []

private def Loop.text (l : Loop) : String :=
  program decls (l.before ++ [s!"  for (i in {l.bounds}) \{"] ++ l.body ++ ["  }", s!"  let e = {l.read};", "  let g = e;"])

/-- What the header of a loop of a function lists but the loop's counter. -/
private def listed (text fn : String) (q : SPos) : Option (List (String × List String)) :=
  (treeOf text).bind fun tree =>
    match SymCode.into (symOf tree) { fn, pos := q, tag := "header" } with
    | .header _ _ h => some ((h.writes.filter fun w => h.counted.map (·.root) != some w.1).map fun (r, p) => (r, placeText p))
    | _ => none

private def sameLists (got : Option (List (String × List String))) (want : List (String × List String)) : Bool :=
  got.any fun ws => ws.length == want.length && want.all ws.contains

/-- Which calls of a program have no usable continuation. -/
private def refused (tree : Tree) (c : SrcCode (sourceStateSettingOf (typeDeclsOf tree))) : List String :=
  (unformedCalls c (Kernel.statesOf c srcDerives)).map (·.2)

/-- The run against its states, and the value it leaves at the place read. -/
private def ranProblems (what text : String) (count : Nat) : List String :=
  problems what text ++ unfinished what text ++
    ((treeOf text).toList.flatMap fun tree => (refused tree (symOf tree)).map fun f => s!"{what}: the call of {f} is not usable") ++
    (if endHolds text "e" [count + 1] 9 then [] else [s!"{what}: the run does not hold 9"]) ++
    (if (derivedValues text [count + 2] "e" [1]).isEmpty then [] else [s!"{what}: the state after the loop derives the old value"])

private def Loop.failures (l : Loop) : List String :=
  ([l.count] :: l.inside).filterMap (fun q =>
    if sameLists (listed l.text "main" q) l.lists then none
    else some s!"{l.what}: the header at {q} lists {listed l.text "main" q}, not {l.lists}") ++
  ranProblems l.what l.text l.count

private def ones := "  let v = array_filled::<u64, 3>(value: 1_u64);"
private def inV := [(binderName "v" [0], ["[*]"])]
private def whole := "  let part = &v[0_u64..3_u64];"
private def last := "  let part = &v[1_u64..3_u64];"

/-! ## Runs and their elements -/

private def runs : List Loop := [
  { what := "copy of a run", before := [ones, last, "  let q = part;"], body := ["    mark(part: q);"], count := 3, lists := inV, read := "v[1_u64]" },
  { what := "run taken of a run, bound", before := [ones, whole, "  let rest = &part^[1_u64..3_u64];"], body := ["    mark(part: rest);"]
    count := 3, lists := inV, read := "v[1_u64]" },
  { what := "run taken of a run, formed in the call", before := [ones, whole], body := ["    mark(part: &part^[1_u64..3_u64]);"]
    count := 2, lists := inV, read := "v[1_u64]" },
  { what := "run taken of a copied run and copied, in the loop", before := [ones, whole, "  let q = part;"]
    body := ["    let rest = &q^[1_u64..3_u64];", "    let s = rest;", "    mark(part: s);"], count := 3, lists := inV, read := "v[1_u64]" },
  { what := "copy of a reference to an element of a run", before := [ones, last, "  let s = &part^[0_u64];", "  let t = s;"]
    body := ["    bump(slot: t);"], count := 4, lists := inV, read := "v[1_u64]" },
  { what := "element of a run, formed in the call", before := [ones, last], body := ["    bump(slot: &part^[0_u64]);"]
    count := 2, lists := inV, read := "v[1_u64]" },
  { what := "element of a range step, formed in the call", before := [ones], body := ["    bump(slot: &v[1_u64..3_u64][0_u64]);"]
    count := 1, lists := inV, read := "v[1_u64]" },
  { what := "element of a range step, bound", before := [ones, "  let s = &v[1_u64..3_u64][0_u64];"], body := ["    bump(slot: s);"]
    count := 2, lists := inV, read := "v[1_u64]" },
  { what := "element at the loop's own index", before := [ones], body := ["    let s = &v[i];", "    bump(slot: s);"]
    count := 1, lists := inV, read := "v[1_u64]", bounds := "1_u64..3_u64" },
  { what := "run written in a loop inside the loop", before := [ones]
    body := [last, "    for (j in 0_u64..2_u64) {", "      mark(part: part);", "    }"], count := 1, lists := inV, read := "v[1_u64]"
    inside := [[1, 0, 1]] },
  { what := "element written by a condition", before := [ones]
    body := ["    if flag(slot: &v[1_u64]) {", "      let z = 0_u64;", "    }"], count := 1, lists := inV, read := "v[1_u64]" },
  { what := "element of a run written by a condition", before := [ones, last]
    body := ["    if flag(slot: &part^[0_u64]) {", "      let z = 0_u64;", "    }"], count := 2, lists := inV, read := "v[1_u64]" },
  { what := "run written by a call whose result is stored", before := [ones, last, "  let k = 0_u64;"]
    body := ["    set k = mark(part: part);"], count := 3, lists := (binderName "k" [2], []) :: inV, read := "v[1_u64]" },
  -- The code does not know which of two runs this is, so any root may change.
  { what := "one of two runs", before := [ones, "  let k = 3_u64;", "  let part = if k == 3_u64 {", "    give &v[1_u64..3_u64];", "  } else {",
      "    give &v[0_u64..2_u64];", "  }"], body := ["    mark(part: part);"], count := 3
    lists := [(binderName "v" [0], []), (binderName "k" [1], [])], read := "v[1_u64]" },
  { what := "copy of a run bound again", before := [ones, "  let part = &v[0_u64..2_u64];", "  set part = &v[1_u64..3_u64];", "  let q = part;"]
    body := ["    mark(part: q);"], count := 4, lists := [(binderName "v" [0], [])], read := "v[1_u64]" }]

/-! ## Fields and payloads above a run -/

private def crate := [ones, "  let w = Row(used: 1_u64, cells: v);", "  let p = Pair(left: 1_u64, right: 2_u64);",
  "  let c = Crate(tag: 5_u64, row: w, pair: p);"]
private def inCrate (path : List String) := [(binderName "c" [3], path)]
private def sack := [ones, "  let k = Full(cells: v, tag: 5_u64);", "  let m = Sack(tag: 6_u64, pack: k);", "  let h = &m;"]
private def inSack := [(binderName "m" [2], [".pack", ".Full.cells", "[*]"])]
private def arms (scrutinee : String) (body : List String) := [s!"    match {scrutinee} \{", "      Bare() => {", "      }",
  "      Full(cells: a, tag: t) => {"] ++ body ++ ["      }", "    }"]

private def nested : List Loop := [
  { what := "run two fields down", before := crate, body := ["    mark(part: &c.row.cells[1_u64..3_u64]);"], count := 4
    lists := inCrate [".row", ".cells", "[*]"], read := "c.row.cells[1_u64]" },
  { what := "run below a reference to a field, formed in the call", before := crate ++ ["  let h = &c.row;"]
    body := ["    mark(part: &h^.cells[1_u64..3_u64]);"], count := 5, lists := inCrate [".row", ".cells", "[*]"], read := "c.row.cells[1_u64]" },
  { what := "run below a copied reference to a field, bound and copied"
    before := crate ++ ["  let h = &c.row;", "  let n = h;", "  let part = &n^.cells[1_u64..3_u64];", "  let q = part;"]
    body := ["    mark(part: q);"], count := 8, lists := inCrate [".row", ".cells", "[*]"], read := "c.row.cells[1_u64]" },
  { what := "run of a reference to an array field", before := crate ++ ["  let h = &c.row.cells;"]
    body := ["    mark(part: &h^[1_u64..3_u64]);"], count := 5, lists := inCrate [".row", ".cells", "[*]"], read := "c.row.cells[1_u64]" },
  { what := "element below a reference to a field", before := crate ++ ["  let h = &c.row;"]
    body := ["    bump(slot: &h^.cells[1_u64]);"], count := 5, lists := inCrate [".row", ".cells", "[*]"], read := "c.row.cells[1_u64]" },
  { what := "field beside an array, below a reference", before := crate ++ ["  let h = &c.row;"]
    body := ["    bump(slot: &h^.used);"], count := 5, lists := inCrate [".row", ".used"], read := "c.row.used" },
  { what := "row that names a field, below a reference to the whole", before := crate ++ ["  let h = &c;"]
    body := ["    raise_left(pair: &h^.pair);"], count := 5, lists := inCrate [".pair", ".left"], read := "c.pair.left" },
  { what := "row that names a field, through a copy", before := crate ++ ["  let h = &c.pair;", "  let q = h;"]
    body := ["    raise_left(pair: q);"], count := 6, lists := inCrate [".pair", ".left"], read := "c.pair.left" },
  { what := "run of a binder's array, formed in the call", before := sack, body := arms "h^.pack" ["        mark(part: &a^[1_u64..3_u64]);"]
    count := 4, lists := inSack, read := "m.pack.Full.cells[1_u64]" },
  { what := "run of a binder's array, bound", before := sack
    body := arms "&h^.pack" ["        let part = &a^[1_u64..3_u64];", "        mark(part: part);"]
    count := 4, lists := inSack, read := "m.pack.Full.cells[1_u64]" },
  { what := "element of a binder's array, below a reference to a field"
    before := sack ++ ["  let n = &h^.pack;"], body := arms "n^" ["        bump(slot: &a^[1_u64]);"]
    count := 5, lists := inSack, read := "m.pack.Full.cells[1_u64]" }]

#eval show IO Unit from do
  let bad := (runs ++ nested).flatMap Loop.failures
  unless bad.isEmpty do throw (IO.userError ("references a loop's calls write through:\n" ++ "\n".intercalate bad))

/-! ## Loops of a function that receives a run

The parameter's referent is the run, a root of its own [STATE-6], so a run or an
element of it changes elements of that root. -/

private def sweep (before body : List String) : String :=
  program (decls ++ "fn sweep(part: &[u64]) -> made: u64 writes(part) {\n" ++
      "".intercalate ((before ++ ["  for (i in 0_u64..2_u64) {"] ++ body ++ ["  }"]).map (· ++ "\n")) ++ "  return 3_u64;\n}\n\n")
    [ones, "  sweep(part: &v[0_u64..3_u64]);", "  let e = v[1_u64];", "  let g = e;"]

private def received : List (String × List String × List String) := [
  ("run of a received run, formed in the call", [], ["    mark(part: &part^[1_u64..3_u64]);"]),
  ("run of a received run, bound", ["  let rest = &part^[1_u64..3_u64];"], ["    mark(part: rest);"]),
  ("element of a run of a received run", ["  let rest = &part^[1_u64..3_u64];"], ["    bump(slot: &rest^[0_u64]);"])]

#eval show IO Unit from do
  let bad := received.flatMap fun (what, before, body) =>
    let text := sweep before body
    let got := listed text "sweep" [before.length]
    (if sameLists got [(referentName "part", ["[*]"])] then [] else [s!"{what}: the header lists {got}"]) ++
      ranProblems what text 1
  unless bad.isEmpty do throw (IO.userError ("loops over a received run:\n" ++ "\n".intercalate bad))

/-! ## Windows through references

`PartialWrites` passes `place_back` a borrow of the window where it is called.
Here the window is reached through a binding, a copy, and a reference formed
below another one. -/

private def windowTy (src : Source) (fn : String) (e : Tree) : Option MT :=
  if [["&", "h", "^", ".", "inner"], ["&", "w", "^"]].contains (e.tokens.map (·.text)) then some (MT.ref (.one PartialWrites.slots))
  else PartialWrites.exprTy src fn e

private def windowCode (src : Source) : SrcCode PartialWrites.setting :=
  Kernel.srcCode PartialWrites.prm { PartialWrites.sp src with exprTy := fun f _ e => windowTy src f.name e } src

private def filling (before : List String) (window : String) : String :=
  "fn main() -> status: std::process::ExitStatus pure {\n  let built = box_slots_new::<u8>(capacity: 4_u64);\n" ++
    "".intercalate (before.map (· ++ "\n")) ++ s!"  for (at in 0_u64..4_u64) \{\n    place_back(window: {window}, value: 3_u8);\n  }\n" ++
    "  return std::process::exit_status(code: 0_u8);\n}\n"

private def windows : List (String × List String × String) := [
  ("bound reference", ["  let w = &built.inner;"], "w"),
  ("copy", ["  let w = &built.inner;", "  let q = w;"], "q"),
  ("field below a reference", ["  let h = &built;"], "&h^.inner"),
  ("referent borrowed again", ["  let w = &built.inner;"], "&w^")]

#eval show IO Unit from do
  let bad := windows.flatMap fun (what, before, window) =>
    match PartialWrites.sourceOf (filling before window) with
    | none => [s!"{what}: does not parse"]
    | some src =>
      let c := windowCode src
      (if PartialWrites.unusable c == [] then [] else [s!"{what}: unusable {PartialWrites.unusable c}"]) ++
        if PartialWrites.headers c == [PartialWrites.filled] then [] else
          [s!"{what}: the headers list {(PartialWrites.headers c).map (·.map fun p => reprStr p)}"]
  unless bad.isEmpty do throw (IO.userError ("windows filled through a reference:\n" ++ "\n".intercalate bad))

/-! ## A call with some of its writes recorded

`place_back` writes two places. Every edge after a call has to record every one
of its writes, by the reference it is through [CALL-6, STATE-3]. -/

private def altered {σ : StateSetting} (c : SrcCode σ) (change : List (String × String) → List (String × String)) : SrcCode σ :=
  { c with arrivals := c.arrivals.map fun (key, es) => (key, es.map fun e => { e with writes := change e.writes }) }

#eval show IO Unit from do
  let some src := PartialWrites.sourceOf PartialWrites.once | throw (IO.userError "does not parse")
  let c := windowCode src
  let kept := (c.arrivals.flatMap (·.2)).filterMap fun e => if e.writes.isEmpty then none else some e.writes.length
  let changes : List (String × (List (String × String) → List (String × String))) := [
    ("the first write missing", (·.drop 1)), ("the last write missing", (·.dropLast)),
    ("another reference", (·.map fun (v, _) => (v, "no reference"))), ("another version", (·.map fun (_, r) => ("no version", r)))]
  let bad := (if kept == [2] then [] else [s!"the edges record {kept} writes"]) ++
    changes.filterMap fun (what, change) =>
      if PartialWrites.unusable (altered c change) == [([1], "place_back")] then none
      else some s!"{what}: unusable {PartialWrites.unusable (altered c change)}"
  -- An edge without the record beside one that has it.
  let beside := { c with arrivals := c.arrivals.map fun (key, es) => (key, es ++ es.map fun e => { e with writes := [] }) }
  let bad := bad ++ if PartialWrites.unusable beside == [([1], "place_back")] then [] else
    [s!"one edge of two without a record: unusable {PartialWrites.unusable beside}"]
  unless bad.isEmpty do throw (IO.userError ("records of place_back:\n" ++ "\n".intercalate bad))

/-! ## Forms the fixture's types cannot run

The fixture's arrays hold integers alone. These read only how each binding is
formed, and give the place a call that writes the binding's whole referent
changes: a run changes elements, one below an element of another run elements of
elements, and a part of an element that part alone [REF-1, REF-4, OWN-13]. -/

private def changedThrough (lines : List String) (x : String) (pos : SPos) : Option (String × List String) := do
  let tree ← treeOf (program "" ("  let w = 0_u64;" :: lines))
  let f ← (readSource tree).fn? "main"
  let place ← referentPlaceAt f pos (binderName x pos)
  let c ← place.changed { path := [] }
  return (place.root, placeText c)

private def inW (path : List String) : Option (String × List String) := some (binderName "w" [0], path)
private def run := "  let r = &w[0_u64..4_u64];"
private def one := "  let s = &r^[1_u64];"
private def full (scrutinee : String) := [s!"  match {scrutinee} \{", "    Bare() => {", "    }", "    Full(cells: c) => {",
  "      let a = &c^[0_u64..2_u64];", "      let d = c;", "    }", "  }"]

private def belowElement := ["  let p = &w.items[2_u64];", "  let a = &p^.cells[0_u64..3_u64];", "  let b = &a^[1_u64..2_u64];"]
#guard changedThrough belowElement "p" [1] == inW [".items", "[*]"]
#guard changedThrough belowElement "a" [2] == inW [".items", "[*]", ".cells", "[*]"]
#guard changedThrough belowElement "b" [3] == inW [".items", "[*]", ".cells", "[*]"]
#guard changedThrough [run, one, "  let t = &s^.name;"] "s" [2] == inW ["[*]"]
#guard changedThrough [run, one, "  let t = &s^.name;"] "t" [3] == inW ["[*]", ".name"]
#guard changedThrough [run, one, "  let a = &s^[0_u64..2_u64];"] "a" [3] == inW ["[*]", "[*]"]
#guard changedThrough [run, one, "  let a = &s^.cells[0_u64..2_u64];"] "a" [3] == inW ["[*]", ".cells", "[*]"]
#guard changedThrough ["  let s = &w[0_u64..4_u64][1_u64];", "  let t = &s^.name;"] "s" [1] == inW ["[*]"]
#guard changedThrough ["  let s = &w[0_u64..4_u64][1_u64];", "  let t = &s^.name;"] "t" [2] == inW ["[*]", ".name"]
#guard changedThrough [run, "  let t = r;", "  let u = &t^[0_u64..2_u64];", "  let q = u;"] "q" [4] == inW ["[*]"]
#guard changedThrough ["  let m = &w;", "  let n = &m^;", "  let o = &n^.cells[0_u64..2_u64];"] "o" [3] == inW [".cells", "[*]"]
-- A binder in a run's element refers to its payload, no run; a run of it is one.
#guard [("s^", [run, one], 3), ("r^[1_u64]", [run], 2), ("&r^[1_u64]", [run], 2)].all fun (scrutinee, before, k) =>
  let text := before ++ full scrutinee
  changedThrough text "c" [k, 1] == inW ["[*]", ".Full.cells"] &&
    changedThrough text "a" [k, 1, 0] == inW ["[*]", ".Full.cells", "[*]"] &&
    changedThrough text "d" [k, 1, 1] == inW ["[*]", ".Full.cells"]

end PartialWritesTesting
