import Fixtures.ReadPrograms
import Fixtures.ReadBodies
import Fixtures.FirstCaseCorners

/-!
# Corners of the forms the declaration records gained (#2172)

Each expected value is worked out from `spec/kernel-spec.md`, by the rule its
group names, and never from the model. The programs combine the selections of
clauses, the bindings of `atomic` statements, integer matches and conditions
with the forms around them, which the tests of each form alone leave out.
-/

namespace Kernel.Modules.Fixtures.DeclarationFormsTesting

open Kernel.Modules
open Kernel.Modules.Fixtures.Forms
open Kernel.ReadRecords (readProgram)

/-! ## Fields that clauses select [MOD-5, MOD-14] -/

/-- Module `data`: a field and a variant's payload of each visibility. Both
variants of `Outcome` name their payload field `code`. -/
def face : String :=
  "public struct Pair { public left: u8; right: u8; } " ++
  "public struct Outer { public open: Pair; shut: Pair; } " ++
  "public struct Cell<T> { public item: T; } " ++
  "public enum Outcome { Known(public code: u8); Hidden(code: u8); } "

/-- The rule and the selected text of each access rejection of module `m`,
whose record `f` holds `text`. -/
def faultsIn (m : ModId) (f : FileId) (text iface main : String) : List (String × String) :=
  let files := [(graphFile, "pkg::data: [];\npkg: [pkg::data];\n"), (dataIface, iface), (rootIface, ""), (rootMain, main)]
  let p := (readProgram (inputOf (.graph []) [[], ["data"]] files)).typed fixtureParams l3Fixture
  if (p.view f).decls.isEmpty || (p.view dataIface).decls.isEmpty then [("a record that does not parse", text)]
  else (mod5 p m ++ mod14 fixtureParams p m).map fun r => (r.rule, sliced text r.site)

/-- What a client of `data` that writes `text` is refused by. -/
def inClient (text : String) : List (String × String) :=
  let text := ("alias Pair = pkg::data::Pair; alias Outer = pkg::data::Outer; alias Cell = pkg::data::Cell; " ++
    "alias Outcome = pkg::data::Outcome; ") ++ text
  faultsIn rootMod rootMain text face text

/-- What `data` itself is refused by where its interface declares `text`. -/
def inOwner (text : String) : List (String × String) :=
  let text := face ++ text
  faultsIn dataMod dataIface text text "fn main() -> result: unit pure { return unit; }"

def differing (judge : String → List (String × String)) (cases : List (String × String × List (String × String))) :
    List String :=
  cases.filterMap fun (what, text, expected) =>
    let got := judge text
    if got == expected then none else some s!"{what}: {got}, not {expected}"

def private5 (fields : List String) : List (String × String) := fields.map ("MOD-5", ·)

/-- A contract over `params`, in a function of the client. -/
def clauses (params : String) (block : String) (results : String := "result: unit") : String :=
  s!"fn f({params}) -> {results} pure contract \{ {block} } \{ return unit; }"

/-- [REL-5] condition 3: a route "may leave out the result's binder exactly
when one result has that type". The routed result need not be the first, as in
the case `call4-pos-omitted-route-binder-with-one-enum-ordinal`. -/
def omittedRoute (first : Bool) (variant : String) : String :=
  clauses "" s!"ensures when {variant}(code: c): c == 0_u8;"
    (if first then "(out: Outcome, n: u8)" else "(n: u8, out: Outcome)")

#eval demand <| differing inClient [
  ("a route without a binder to the first result", omittedRoute true "Hidden", private5 ["code"]),
  ("a public payload of the first result", omittedRoute true "Known", []),
  ("a public payload of the second result", omittedRoute false "Known", [])]

#eval demand <| differing inClient [
  ("a route without a binder to the second result", omittedRoute false "Hidden", private5 ["code"])]

/-- [REL-1]: a definition's "name stands for that right-hand side, substituted
before formation", so a step after it is a step after the place it names. The
compiler's test `moved_clause_corners` reads `define q = p;` then `q.right` so. -/
def defined (block : String) : String := clauses "p: Pair, o: Outer" block

#eval demand <| differing inClient [
  ("a public field below a definition", defined "define q = p; requires q.left == 0_u8;", []),
  ("a private field in a definition of a place", defined "define q = o.shut; requires q.left == 0_u8;", private5 ["shut"])]

#eval demand <| differing inClient [
  ("a private field below a definition", defined "define q = p; requires q.right == 0_u8;", private5 ["right"])]

#eval demand <| differing inClient [
  ("a private field below a definition of a definition",
    defined "define q = o; define r = q.open; requires r.right == 0_u8;", private5 ["right"])]

-- a definition's name stands for a place with any steps, and a prelude enum's
-- variant selects its result by the type each result has [REL-1, REL-5]
#eval demand <| ["left", "right"].flatMap fun field =>
  let expected := if field == "left" then [] else private5 ["right"]
  let reading (params row block : String) := s!"fn f({params}) -> result: unit {row} contract \{ {block} } \{ return unit; }"
  let small (x : String) := s!"{x}.{field} == 0_u8;"
  differing inClient [
    ("a definition of a referent", reading "p: &Pair" "reads(p)" ("define q = p^; requires " ++ small "q"), expected),
    ("a referent step after a definition", reading "p: &Pair" "reads(p)" ("define q = p; requires " ++ small "q^"), expected),
    ("a definition of an element", reading "xs: &[Pair]" "reads(xs)" ("define q = xs^[0_u64]; requires " ++ small "q"), expected),
    ("a definition in a range clause", reading "xs: &[Pair]" "reads(xs)"
      ("define all = xs^; requires forall low(i in 0_u64..xs^.len): " ++ small "all[i]"), expected),
    ("a definition in a postcondition's entry former", reading "p: &Pair" "writes(p)"
      s!"define q = p; ensures entry(q^.{field}) == p^.left;", expected),
    ("a prelude payload of the second result", clauses "" ("ensures when Some(value: q): " ++ small "q") "(n: u8, out: Option<Pair>)",
      expected),
    ("a prelude payload beside another prelude enum", clauses "" ("ensures when Some(value: q): " ++ small "q")
      "(state: Result<u8, Overflow>, out: Option<Pair>)", expected),
    ("a payload with its result named", clauses "" ("ensures when out is Some(value: q): " ++ small "q")
      "(first: Option<Pair>, out: Option<Pair>)", expected)]

#eval demand <| differing inClient [
  ("a private payload below a definition", clauses "o: Outcome" "define q = o; requires q.Hidden.code == 0_u8;", private5 ["code"]),
  ("a public payload below a definition", clauses "o: Outcome" "define q = o; requires q.Known.code == 0_u8;", [])]

-- the steps of a read [REL-2] and of an effect path [EFF-1]
#eval demand <| differing inClient [
  ("a private payload step", clauses "o: Outcome" "requires o.Hidden.code == 0_u8;", private5 ["code"]),
  ("a public payload step", clauses "o: Outcome" "requires o.Known.code == 0_u8;", []),
  ("a private payload in a row", "fn f(o: &Outcome) -> result: unit reads(o.Hidden.code) { return unit; }", private5 ["code"]),
  ("a public payload in a row", "fn f(o: &Outcome) -> result: unit reads(o.Known.code) { return unit; }", []),
  ("a private step before a public one", clauses "o: Outer" "requires o.shut.left == 0_u8;", private5 ["shut"]),
  ("a public step before a private one", clauses "o: Outer" "requires o.open.right == 0_u8;", private5 ["right"]),
  ("public steps", clauses "o: Outer" "requires o.open.left == 0_u8;", []),
  ("an entry former", "fn f(p: &Pair) -> result: unit writes(p) contract { ensures entry(p^.right) == p^.left; } { return unit; }",
    private5 ["right"]),
  ("a range clause's guard and conclusion", "fn f(xs: &[Pair]) -> result: unit reads(xs) contract { " ++
    "requires forall all(i in 0_u64..xs^.len) when xs^[i].left == 0_u8: xs^[i].right == 0_u8; } { return unit; }",
    private5 ["right"]),
  ("a selection in a subscript", "fn f(xs: &[u8], p: Pair) -> result: unit reads(xs) contract { requires xs^[p.right] == 0_u8; } { return unit; }",
    private5 ["right"]),
  ("a field of a substituted type", clauses "c: Cell<Pair>" "requires c.item.right == 0_u8;", private5 ["right"]),
  ("a field in a box", clauses "b: Box<Pair>" "requires b.inner.right == 0_u8;", private5 ["right"]),
  ("a type's range clause", "struct Two { pairs: Array<Pair, 2>; invariant (s): forall all(i in 0_u64..2_u64): s.pairs[i].right == 0_u8; }",
    private5 ["right"]),
  ("a header's range clause", "fn f(xs: Array<Pair, 2>) -> result: unit pure { " ++
    "loop (invariant forall all(i in 0_u64..2_u64): xs[i].right == 0_u8) { break; } return unit; }", private5 ["right"])]

/-- A body with a proof over a binding, `field` being the one it selects. -/
def held (params body : String) (before : String := "") : String :=
  before ++ s!"fn f({params}) -> result: unit pure \{ {body} return unit; }"

-- each kind of binding a local invariant may read [REL-3, TYPE-6]
#eval demand <| ["left", "right"].flatMap fun field =>
  let proof (x : String) := s!"invariant small: {x}.{field} == 0_u8;"
  let expected := if field == "left" then [] else private5 ["right"]
  differing inClient [
    ("a destructuring's binder", held "o: Outer" ("let Outer(open: inner, ..) = o; " ++ proof "inner"), expected),
    ("a binder list's binder", held "p: Pair" ("let (n, q) = two(p: p); " ++ proof "q")
      "fn two(p: Pair) -> (a: u8, b: Pair) pure { return 0_u8, p; } ", expected),
    ("an arm's binder in a value match", held "g: Got"
      ("let x = match g { One(pair: inner) => { " ++ proof "inner" ++ " give 1_u8; } } ") "enum Got { One(pair: Pair); } ", expected),
    ("a binding in a second link", held "p: Pair, a: Bool, b: Bool"
      ("if a { } else if b { let q = p; " ++ proof "q" ++ " } else { } "), expected),
    ("siblings of one spelling", held "p: Pair, own: Own, a: Bool"
      ("if a { let q = own; " ++ proof "q" ++ " } else { let q = p; " ++ proof "q" ++ " } ") "struct Own { left: u8; right: u8; } ",
      expected)]

-- a state's binding, in the guard, the block and a proof in it [SHARE-2]; the
-- record gives a place of executable code one site (`PlaceW.site`), so a body's
-- selection is rejected at its whole place
#eval demand <| ["left", "right"].flatMap fun field =>
  let expected := if field == "left" then [] else private5 ["right"]
  let place := if field == "left" then [] else private5 ["v^.right"]
  let atomic (guard block : String) :=
    s!"fn f(c: Shared<Pair>) -> result: unit pure waits \{ atomic v = &c {guard}\{ {block} } return unit; }"
  differing inClient [
    ("a guard", atomic s!"when v^.{field} == 0_u8 " "", place),
    ("a block", atomic "" s!"let x = v^.{field};", place),
    ("a proof in a block", atomic "" s!"let x = v^.left; invariant small: v^.{field} == 0_u8;", expected)]

/-- A function of the interface: its clients' access counts where it is public. -/
def published (pub : Bool) (signature : String) : String :=
  (if pub then "public " else "") ++ "fn f" ++ signature ++ " doc \"States a contract.\";"

#eval demand <| [true, false].flatMap fun pub =>
  let expected (x : String) := if pub then [("MOD-14", x)] else []
  differing inOwner [
    ("a payload step", published pub "(o: Outcome) -> result: unit pure contract { requires o.Hidden.code == 0_u8; }", expected "code"),
    ("a public payload step", published pub "(o: Outcome) -> result: unit pure contract { requires o.Known.code == 0_u8; }", []),
    ("a payload in a row", published pub "(o: &Outcome) -> result: unit reads(o.Hidden.code)", expected "code"),
    ("a public payload in a row", published pub "(o: &Outcome) -> result: unit reads(o.Known.code)", []),
    ("a private step before a public one", published pub "(o: Outer) -> result: unit pure contract { requires o.shut.left == 0_u8; }",
      expected "shut"),
    ("a public payload of the second result", published pub "() -> (n: u8, out: Outcome) pure contract { ensures when Known(code: c): c == 0_u8; }", [])]

#eval demand <| differing inOwner [
  ("a public function's route without a binder to the second result",
    published true "() -> (n: u8, out: Outcome) pure contract { ensures when Hidden(code: c): c == 0_u8; }", [("MOD-14", "code")])]

#eval demand <| differing inOwner [
  ("a public function's field below a definition",
    published true "(p: Pair) -> result: unit pure contract { define q = p; requires q.right == 0_u8; }", [("MOD-14", "right")])]

/-! ## Names, matches and conditions, judged by chapters 5 and 6 -/

/-- Programs with the rule and condition that refuse each, none where it is accepted. -/
def misjudged (cases : List (String × String × Option (String × Option String))) : List String :=
  cases.filterMap fun (what, text, expected) =>
    let right : Bool := match expected with
      | none => Forms.accepted text
      | some r => Forms.refusal text == some r
    if right then none else some s!"{what}: accepted {Forms.accepted text}, refused by {Forms.refusal text}, not {expected}"

def atomics (params body : String) : String := s!"fn f({params}) -> result: unit pure waits \{ {body} return unit; }"

-- [SHARE-2] "no handle forms a path through a binding", and each binding is in
-- scope in the guard and the block alone; [TYPE-6] conditions 4 and 5
#eval demand <| misjudged [
  ("two bindings in the guard and the block", atomics "a: SharedRead<u64>, b: Shared<u64>"
    "atomic v = &a, w = &b when w^ == v^ { set w^ = v^; }", none),
  ("two bindings of one spelling", atomics "a: SharedRead<u64>, b: Shared<u64>" "atomic v = &a, v = &b { let x = v^; }",
    some ("TYPE-6", some "condition 4")),
  ("a binding that takes a parameter's spelling", atomics "a: Shared<u64>" "atomic a = &a { set a^ = 1_u64; }",
    some ("TYPE-6", some "condition 5")),
  ("a handle through an earlier binding", atomics "a: Shared<Shared<u64>>" "atomic v = &a, w = &v^ { set w^ = 1_u64; }",
    some ("TYPE-5", some "condition 2")),
  ("a binding after its block", atomics "a: Shared<u64>" "atomic v = &a { set v^ = 1_u64; } let x = v^;",
    some ("TYPE-5", some "condition 2")),
  ("one spelling for two states", atomics "a: Shared<u64>, b: Shared<u8>"
    "atomic v = &a { set v^ = 1_u64; } atomic v = &b { set v^ = 1_u8; }", none),
  ("the first state's type in the second block", atomics "a: Shared<u64>, b: Shared<u8>"
    "atomic v = &a { set v^ = 1_u64; } atomic v = &b { set v^ = 1_u64; }", some ("TYPE-5", some "condition 4"))]

-- [TYPE-5] gives a scrutinee "an enum or an integer type", by its own parameter's bound
#eval demand <|
  let arms (t : String) := " { 0_" ++ t ++ " => { return 0_u8; } else => { return 1_u8; } } }"
  misjudged [
    ("the second of two parameters", "fn f<A: copy, N: Int>(a: A, n: N) -> result: u8 pure { match n" ++ arms "N", none),
    ("the first, with no integer bound", "fn f<A: copy, N: Int>(a: A, n: N) -> result: u8 pure { match a" ++ arms "N",
      some ("TYPE-5", some "condition 4")),
    ("a field of a parameter's type", "struct W<T> { x: T; } fn f<N: Int>(w: W<N>) -> result: u8 pure { match w.x" ++ arms "N", none),
    ("a local reference's referent", "fn f<N: Int>(n: N) -> result: u8 pure { let r = &n; match r^" ++ arms "N", none),
    ("a local reference", "fn f<N: Int>(n: N) -> result: u8 pure { let r = &n; match r" ++ arms "N",
      some ("TYPE-7", some "condition 1"))]

/-- The rule alone: OP-5 has no numbered condition. -/
def misruled (cases : List (String × String × Option String)) : List String :=
  cases.filterMap fun (what, text, expected) =>
    let right : Bool := match expected with
      | none => Forms.accepted text
      | some r => (Forms.refusal text).any fun x => x.1 == r
    if right then none else some s!"{what}: accepted {Forms.accepted text}, refused by {Forms.refusal text}, not {expected}"

-- [OP-5] judges "each further conditional link", statement and value alike
#eval demand <|
  let on (params body : String) := s!"fn f({params}) -> result: u8 pure \{ {body} }"
  misruled [
    ("a second link", on "b: Bool, x: u64" "if b { return 1_u8; } else if x { return 2_u8; } return 0_u8;", some "OP-5"),
    ("a second link that is a Bool", on "b: Bool, x: Bool" "if b { return 1_u8; } else if x { return 2_u8; } return 0_u8;", none),
    ("a branch value", on "x: u64" "let y = if x { give 1_u8; } else { give 0_u8; } return y;", some "OP-5"),
    ("a branch value over a Bool", on "x: Bool" "let y = if x { give 1_u8; } else { give 0_u8; } return y;", none),
    ("another enum", on "x: Option<Bool>" "if x { return 1_u8; } return 0_u8;", some "OP-5"),
    ("a truth row", on "a: Bool, b: Bool" "if band(a, b) { return 1_u8; } return 0_u8;", none),
    ("a local reference", on "x: Bool" "let r = &x; if r { return 1_u8; } return 0_u8;", some "TYPE-7"),
    ("a local reference's referent", on "x: Bool" "let r = &x; if r^ { return 1_u8; } return 0_u8;", none)]

/-! ## The state's type where chapter 7 reads it -/

/-- Two statements of one block bind one spelling to states of two types. -/
def siblingStates : Bool := Id.run do
  let some inp := Kernel.ReadBodies.Fixtures.inputsOf ("fn f(a: Shared<u64>, b: Shared<u8>, go: Bool) -> result: unit pure waits { " ++
    "if go { atomic v = &a { set v^ = 1_u64; } atomic v = &b { set v^ = 1_u8; } } return unit; }") | return false
  let some tys := inp.types "f" | return false
  return tys.binding [0, 0, 0, 0] "v" == some (Ty.u64, .ref) && tys.binding [0, 0, 1, 0] "v" == some (Ty.u8, .ref)

#guard siblingStates

/-! ## A guard's calls [SHARE-2, EFF-5]

A guard "writes no path", the starting strand's own places included, and a
call writes what its declared row says, whatever its parameters' kinds. -/

def guardOver (row : String) : String := FirstCaseCorners.textOf [
  s!"fn check(state: &u8, mark: &u8) -> result: Bool {row} repeatable \{",
  "  return True();",
  "}",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u8>(value: 1_u8);",
  "  let seen = 0_u8;",
  "  atomic value = &cell when check(state: value, mark: &seen) {",
  "    set value^ = 2_u8;",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

#eval demand <| [("pure", []), ("reads(state), reads(mark)", []), ("reads(state), writes(mark)", ["SHARE-2"]),
    ("reads(mark), writes(state)", ["SHARE-2"])].filterMap fun (row, expected) =>
  let got := FirstCaseCorners.rulesOf (guardOver row)
  if got == some expected then none else some s!"a guard's call with the row {row}: {got}, not {expected}"

end Kernel.Modules.Fixtures.DeclarationFormsTesting
