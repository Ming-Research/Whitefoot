import Fixtures.SuppliedCallConditions
import Fixtures.StateJudgments

/-!
# Taken values and chosen elements, against a list and the draft

The rows at the ends of a window are replayed on a list, which is what OP-17 says they do.
The state must derive each value that `take_back` gives in that replay and no other value the
program writes. The run of the program must return the last one. The programs of the second
part choose a whole path of a nested array, so that the two positions of the path belong
together [DER-1].
-/

namespace Review2293

open Kernel Kernel.Prelude Fixture CallForms CallFormsTesting SuppliedCallStates SuppliedCallConditions

private def u8 : Ty := .int 8 false
private def owned (xs : List String) (t : Ty) : List (String × MT) := xs.map (·, .owned t)

/-! ## Rows at both ends, replayed on a list [OP-17, STATE-3] -/

inductive Step where
  | back (n : Nat)
  | front (n : Nat)
  | takeBack
  | takeFront
  | put (at_ n : Nat)

/-- The window's elements in order and the values `take_back` gave. -/
def replay (steps : List Step) : List Nat × List Nat :=
  steps.foldl (init := ([], [])) fun (w, out) s => match s with
    | .back n => (w ++ [n], out)
    | .front n => (n :: w, out)
    | .takeBack => (w.dropLast, out ++ w.getLast?.toList)
    | .takeFront => (w.drop 1, out)
    | .put i n => (w.set i n, out)

private def typedRing (prm : RowParams) : RowParams :=
  { prm with subscript := fun _ _ => some (Kernel.siteSubscript "Ring") }

/-- The program of the steps, whose results of `take_back` are `b0`, `b1` and so on. -/
def scripted (what : String) (ring : Bool) (cap : Nat) (steps : List Step) : Prog :=
  let shape := Ty.prelude (if ring then "Ring" else "Slots") [u8] [.lit cap]
  let make := if ring then "ring_new" else "slots_new"
  let (lines, rows, backs, fronts) := steps.foldl
    (init := (([] : List String), ([] : List String), 0, 0)) fun (ls, rs, b, f) s => match s with
      | .back n => (ls ++ [s!"  place_back(window: &w, value: {n}_u8);"], rs ++ ["place_back"], b, f)
      | .front n => (ls ++ [s!"  place_front(window: &w, value: {n}_u8);"], rs ++ ["place_front"], b, f)
      | .takeBack => (ls ++ [s!"  let b{b} = take_back(window: &w);"], rs ++ ["take_back"], b + 1, f)
      | .takeFront => (ls ++ [s!"  let f{f} = take_front(window: &w);"], rs ++ ["take_front"], b, f + 1)
      | .put i n => (ls ++ [s!"  set w[{i}_u64] = {n}_u8;"], rs, b, f)
  { what, env := ends 0 (Int.ofNat ((replay steps).2.getLast?.getD 0))
    picks := (make, [u8], [.lit cap]) :: rows.map ((·, [shape, u8], []))
    text := FirstCaseCorners.textOf (mainOf ([s!"  let w = {make}::<u8, {cap}>();"] ++ lines ++ [exits s!"b{backs - 1}"]))
    tys := owned ["w"] shape ++ owned ((List.range backs).map (s!"b{·}") ++ (List.range fronts).map (s!"f{·}")) u8
    typed := if ring then typedRing else id }

/-- Of the values from 0 to 9, those the state before the statement at `pos` derives for `x`. -/
def derivedValues (p : Prog) (pos : SPos) (xs : List String) : Option (List (List Nat)) := do
  let l ← p.linked
  let st ← (Kernel.statesOf (p.sym l) p.derives).lookup { fn := "main", pos }
  return xs.map fun x => (List.range 10).filter fun n => [Cmp.ge, .le].all fun op =>
    p.derives st (.holds .localInvariant 0 (.rel (.cmp op (.name x) (.lit 8 false (Int.ofNat n)))) none)

def scripts : List (String × Bool × Nat × List Step) := [
  ("both ends, then all from the back", true, 3,
    [.back 1, .back 2, .front 3, .takeBack, .back 4, .takeBack, .takeBack, .takeBack]),
  ("a front element taken between", true, 3,
    [.front 1, .front 2, .back 3, .takeFront, .front 4, .takeBack, .takeBack, .takeBack]),
  ("a write past the ring's wrap", true, 3,
    [.back 1, .back 2, .takeFront, .back 3, .back 4, .put 1 9, .takeBack, .takeBack, .takeBack]),
  ("writes before and after a front placement", true, 3,
    [.front 1, .back 2, .put 0 9, .front 3, .put 1 8, .takeBack, .takeBack, .takeBack]),
  ("writes between takes", false, 3,
    [.back 1, .back 2, .takeBack, .back 3, .put 1 9, .takeBack, .put 0 8, .takeBack]),
  ("emptied at the front, then filled", true, 1, [.back 1, .takeFront, .back 2, .takeBack]),
  ("emptied at the back, then filled at both ends", true, 2,
    [.front 1, .takeBack, .front 2, .back 3, .takeFront, .takeBack]),
  ("two writes of one element", false, 2, [.back 1, .put 0 5, .put 0 6, .back 2, .takeBack, .takeBack])]

#eval report "scripts" (scripts.map fun (what, ring, cap, steps) => scripted what ring cap steps)

#eval FirstCaseCorners.expectNone "values of the scripts" <| scripts.flatMap fun (what, ring, cap, steps) =>
  let want := (replay steps).2
  let got := derivedValues (scripted what ring cap steps) [steps.length + 1] ((List.range want.length).map (s!"b{·}"))
  FirstCaseCorners.problem (got == some (want.map ([·]))) s!"{what}: {repr got}, not {want}"

/-! ## Windows in fields, windows that move, and elements with fields -/

private def slots (t : Ty) (n : Nat) : Ty := Ty.prelude "Slots" [t] [.lit n]

/-- A program with a claim list: each name and the values derived for it. -/
structure Claimed where
  prog : Prog
  /-- Whether the program is also run. The values come from the list and the rules either way. -/
  ran : Bool := true
  values : List (String × List Nat)

private def pairDecl : List String := ["struct Pair {", "  p: Slots<u8, 1>;", "  q: Slots<u8, 1>;", "}", ""]

private def inFields : Claimed where
  prog := {
    what := "windows in two fields of one record", env := ends 0 9
    picks := [("slots_new", [u8], [.lit 1]), ("slots_new", [u8], [.lit 1])] ++
      ["place_back", "place_back", "take_back", "take_back"].map ((·, [slots u8 1, u8], []))
    text := FirstCaseCorners.textOf (pairDecl ++ mainOf ["  let a = slots_new::<u8, 1>();", "  let b = slots_new::<u8, 1>();",
      "  let h = Pair(p: move a, q: move b);", "  place_back(window: &h.p, value: 7_u8);",
      "  place_back(window: &h.q, value: 9_u8);", "  let x = take_back(window: &h.p);", "  let y = take_back(window: &h.q);",
      exits "y"])
    own := [("Pair", record [("p", slots u8 1), ("q", slots u8 1)])]
    tys := owned ["a", "b"] (slots u8 1) ++ owned ["h"] (ownTy "Pair") ++ owned ["x", "y"] u8 }
  values := [("x", [7]), ("y", [9])]

/-- Both claims are in the same program. Each negative changes exactly one result. -/
def fieldClaims : Prog :=
  let p := inFields.prog
  let claims := "  invariant first: x == 7_u8;\n  invariant second: y == 9_u8;\n"
  { p with text := p.text.replace (exits "y") (claims ++ exits "y") }

def fieldErrors : List (String × String × Nat) :=
  [("x == 7_u8", "x == 9_u8", 0), ("y == 9_u8", "y == 7_u8", 1)]

#eval report "both field claims" [fieldClaims]

#eval FirstCaseCorners.expectNone "wrong field claims" <| fieldErrors.flatMap fun (good, bad, index) =>
  let changed := fieldClaims.text.replace good bad
  if (fieldClaims.text.splitOn good).length != 2 || fieldClaims.text.contains bad ||
      changed.replace bad good != fieldClaims.text then [s!"ambiguous change of {good}"]
  else refusedFor { fieldClaims with text := changed, what := bad }
    s!"main at [6], phase 0, edge 0 invariant {index}: refused"

/-- The reference to one field was formed before the other field's window was filled. -/
private def heldField : Claimed where
  prog := { inFields.prog with
    what := "a reference held past a row at the other field"
    text := FirstCaseCorners.textOf (pairDecl ++ mainOf ["  let a = slots_new::<u8, 1>();", "  let b = slots_new::<u8, 1>();",
      "  let h = Pair(p: move a, q: move b);", "  let r = &h.q;", "  place_back(window: &h.p, value: 7_u8);",
      "  place_back(window: r, value: 9_u8);", "  let x = take_back(window: &h.p);", "  let y = take_back(window: &h.q);",
      exits "y"])
    tys := inFields.prog.tys ++ [("r", .ref (.one (slots u8 1)))] }
  values := [("x", [7]), ("y", [9])]

/-- The places differ by a literal subscript alone. What the rows require of the inner
lengths is not asked here. -/
private def nested : Claimed where
  prog := {
    what := "windows that are two elements of one window"
    picks := [("slots_new", [u8], [.lit 1]), ("slots_new", [u8], [.lit 1]), ("slots_new", [slots u8 1], [.lit 2])] ++
      ["place_back", "place_back"].map ((·, [slots (slots u8 1) 2, slots u8 1], [])) ++
      ["place_back", "place_back", "take_back", "take_back"].map ((·, [slots u8 1, u8], []))
    text := FirstCaseCorners.textOf (mainOf ["  let a = slots_new::<u8, 1>();", "  let b = slots_new::<u8, 1>();",
      "  let o = slots_new::<Slots<u8, 1>, 2>();", "  place_back(window: &o, value: move a);",
      "  place_back(window: &o, value: move b);", "  place_back(window: &o[0_u64], value: 7_u8);",
      "  place_back(window: &o[1_u64], value: 9_u8);", "  let x = take_back(window: &o[0_u64]);",
      "  let y = take_back(window: &o[1_u64]);", exits "y"])
    tys := owned ["a", "b"] (slots u8 1) ++ owned ["o"] (slots (slots u8 1) 2) ++ owned ["x", "y"] u8 }
  ran := false
  values := [("x", [7]), ("y", [9])]

private def moved : Claimed where
  prog := {
    what := "a filled window moved to another binding", env := ends 0 7
    picks := ("slots_new", [u8], [.lit 1]) :: ["place_back", "take_back"].map ((·, [slots u8 1, u8], []))
    text := FirstCaseCorners.textOf (mainOf ["  let w = slots_new::<u8, 1>();", "  place_back(window: &w, value: 7_u8);",
      "  let v = move w;", "  let x = take_back(window: &v);", "  let t = x;", exits "t"])
    tys := owned ["w", "v"] (slots u8 1) ++ owned ["x", "t"] u8 }
  values := [("x", [7]), ("t", [7])]

/-- `let i = 0_u64` gives `i` the value of a literal, which settles the offset [STATE-3]. -/
private def namedOffset : Claimed where
  prog := {
    what := "a write at an offset a binding names", env := ends 0 9
    picks := ("slots_new", [u8], [.lit 1]) :: ["place_back", "take_back"].map ((·, [slots u8 1, u8], []))
    text := FirstCaseCorners.textOf (mainOf ["  let w = slots_new::<u8, 1>();", "  place_back(window: &w, value: 7_u8);",
      "  let i = 0_u64;", "  set w[i] = 9_u8;", "  let x = take_back(window: &w);", exits "x"])
    tys := owned ["w"] (slots u8 1) ++ owned ["i"] (.int 64 false) ++ owned ["x"] u8 }
  values := [("x", [9])]

/-- The element is read through the value handed over and keeps its field. -/
private def withField : Claimed where
  prog := {
    what := "an element with a field", env := ends 0 7
    picks := ("slots_new", [ownTy "Ticket"], [.lit 2]) ::
      ["place_back", "place_back", "take_back", "take_back"].map ((·, [slots (ownTy "Ticket") 2, ownTy "Ticket"], []))
    text := FirstCaseCorners.textOf (["nocopy struct Ticket {", "  value: u8;", "}", ""] ++
      mainOf ["  let w = slots_new::<Ticket, 2>();", "  let a = Ticket(value: 7_u8);", "  let b = Ticket(value: 9_u8);",
        "  place_back(window: &w, value: move a);", "  place_back(window: &w, value: move b);",
        "  let c = take_back(window: &w);", "  let d = take_back(window: &w);", "  let x = c.value;", "  let y = d.value;",
        exits "y"])
    own := [("Ticket", { record [("value", u8)] with modifier := .nocopy })]
    tys := owned ["w"] (slots (ownTy "Ticket") 2) ++ owned ["a", "b", "c", "d"] (ownTy "Ticket") ++ owned ["x", "y"] u8 }
  ran := false
  values := [("x", [9]), ("y", [7])]

/-- One arm writes the element, so after the branch neither value is the element's on both. -/
private def oneArm : Claimed where
  prog := {
    what := "an element written in one arm", env := ends 0 9
    picks := ("slots_new", [u8], [.lit 1]) :: ["place_back", "take_back"].map ((·, [slots u8 1, u8], []))
    text := FirstCaseCorners.textOf (["fn one() -> given: u8 pure {", "  return 1_u8;", "}", ""] ++
      mainOf ["  let w = slots_new::<u8, 1>();", "  place_back(window: &w, value: 7_u8);",
      "  let c = one();", "  if c == 1_u8 {", "    set w[0_u64] = 9_u8;", "  }", "  let x = take_back(window: &w);", exits "x"])
    tys := owned ["w"] (slots u8 1) ++ owned ["c", "x"] u8 }
  values := [("x", [])]

private def claimed : List Claimed := [inFields, heldField, nested, moved, namedOffset, withField, oneArm]

#eval report "windows elsewhere" ((claimed.filter (·.ran)).map (·.prog))

-- Of `oneArm` only the false value is required to stay open. Its true one rests on the arm taken.
#eval FirstCaseCorners.expectNone "values of windows elsewhere" <| claimed.flatMap fun c =>
  let last := (c.prog.text.splitOn "fn main").getLast?.getD ""
  let inMain := (last.splitOn "\n").filter fun line => line.startsWith "  " && !line.startsWith "   " && line != "  }"
  let got := derivedValues c.prog [inMain.length - 1] (c.values.map (·.1))
  FirstCaseCorners.problem (got.any fun g => (g.zip c.values).all fun (found, _, want) =>
    if want.isEmpty then !found.contains 7 else found == want) s!"{c.prog.what}: {repr got}, not {repr c.values}"

end Review2293

/-! ## Whole paths that branches choose [DER-1] -/

namespace Review2293.Chosen

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

private def function (type row : String) (needs body : List String) (claim : String) : String :=
  "fn at(v: &" ++ type ++ ", i: u64, k: u64, m: u64, b: u64) -> r: u64 " ++ row ++ " contract {\n" ++
    "  requires i <= 2_u64;\n  requires k <= 2_u64;\n  requires m <= 2_u64;\n" ++
    String.join (needs.map fun r => "  requires " ++ r ++ ";\n") ++ "} {\n" ++
    String.join (body.map fun l => "  " ++ l ++ "\n") ++ "  invariant present: " ++ claim ++ ";\n  return 3_u64;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n"

private def flat (needs body : List String) (claim := "v^[j] is Some") (row := "pure") : String :=
  function "Array<Option<u64>, 8>" row needs body claim
private def nested (needs body : List String) : String :=
  function "Array<Array<Option<u64>, 8>, 8>" "pure" needs body "v^[p][q] is Some"

private def refusals (text : String) : Option (Refusals × List String) := (treeOf text).map fun tree =>
  let src := readSource tree
  let d := typeDeclsOf tree
  let d := { d with enums := ("Option", [("None", []), ("Some", [("value", .int .u64)])]) :: d.enums }
  let sp := sourceParams src (fnInfos tree src d) d
  let prm := paramsFor []
  let c := Kernel.srcCode prm sp src
  (refusalsOf sp src c srcDerives, codeProblems prm src c srcDerives)

private def tags (xs : List String) : List String := xs.map fun x => s!"v^[{x}] is Some"
private def three : List String :=
  ["let j = i;", "if b == 0_u64 {", "  set j = k;", "} else if b == 1_u64 {", "  set j = m;", "}"]
private def twice : List String :=
  ["let j = i;", "if b == 0_u64 {", "  set j = k;", "}", "if b == 1_u64 {", "  set j = m;", "}"]
private def together : List String :=
  ["let p = i;", "let q = k;", "if b == 0_u64 {", "  set p = k;", "  set q = i;", "}"]
private def apart : List String :=
  ["let p = i;", "let q = k;", "if b == 0_u64 {", "  set p = k;", "}", "if m == 0_u64 {", "  set q = i;", "}"]
private def crossed : List String := ["v^[i][k] is Some", "v^[k][i] is Some"]

private def programs : List (String × String × Nat) := [
  ("one of three elements", flat (tags ["i", "k", "m"]) three, 0),
  ("one of three, the last unknown", flat (tags ["i", "k"]) three, 1),
  ("one of three, the middle unknown", flat (tags ["i", "m"]) three, 1),
  ("two branches in a row", flat (tags ["i", "k", "m"]) twice, 0),
  ("two branches in a row, the first choice unknown", flat (tags ["i", "m"]) twice, 1),
  ("equal by two bounds", flat ("m <= k" :: "k <= m" :: tags ["k"]) ["let j = m;"], 0),
  ("one bound alone", flat ("m <= k" :: tags ["k"]) ["let j = m;"], 1),
  ("another variant", flat (tags ["i", "k"]) ["let j = i;", "if b == 0_u64 {", "  set j = k;", "}"] "v^[j] is None", 1),
  ("both positions chosen in one arm", nested crossed together, 0),
  ("each position chosen by a branch of its own", nested crossed apart, 1),
  ("both positions in one arm, one path unknown", nested (crossed.take 1) together, 1),
  -- A write of the observed element ends what the requirement says of it [STATE-3].
  ("the observed element written over",
    flat ("m == k" :: tags ["k"]) ["let j = m;", "set v^[k] = None<u64>();"] (row := "writes(v)"), 1),
  ("an element written that may be the observed one",
    flat ("m == k" :: tags ["k"]) ["let j = m;", "set v^[i] = None<u64>();"] (row := "writes(v)"), 1)]

#eval show IO Unit from do
  let wrong := programs.filterMap fun (what, text, n) =>
    let got := refusals text
    if got.any fun (r, bad) => bad.isEmpty && r == { invariant := n } then none else some s!"{what}: {repr got}, not {n}"
  unless wrong.isEmpty do throw (IO.userError ("\n".intercalate wrong))

end Review2293.Chosen
