import Fixtures.LeavingAtomicTesting
import Fixtures.TypedWalks

/-!
# The types of the roots of more programs (#2031)

`TypedWalks.lean` compares both whole programs with `SourceRootsTyped`. These
programs have the forms that introduce a root and that those two have not, or
have in one place only: slots of one name at two stages of a result list, a
call's result bound at a later point than the call, a starting call's result
bound at its join, an atomic statement's state beside a captured reference, a
reference copied and rebound around a loop, and deliveries of one initializer
from several places. After every prefix of the acts of every edge, each root
has the source's type.
-/

namespace RootTypes

open Kernel Fixture TypedWalks.Roots

/-- The parameters that resolve the calls of objects too. -/
def params : RowParams :=
  { DeclaredPlaces.params with
    callee := fun src path =>
      match firstCaseParams.callee src path with
      | .unresolved _ => DeclaredPlaces.params.callee src path
      | c => c }

/-- For each function of a program: whether the bindings' types meet the
source's equations, whether any root was compared, and the wrong ones. -/
def compared (text : String) : List (Bool × Bool × List (String × String)) :=
  ((DeclaredPlaces.treeOf text).map fun tree =>
    let sp := DeclaredPlaces.declaredParams tree none
    let src := readSource tree
    wrong params sp src (DeclaredPlaces.symOf tree none params) srcDerives (given params sp src)).getD []

def fnText (header : String) (body : List String) : String :=
  s!"fn {header} \{\n" ++ String.join (body.map ("  " ++ · ++ "\n")) ++ "}\n\n"

def text (decls : String) (body : List String) : String :=
  decls ++ (fnText "main() -> status: std::process::ExitStatus pure waits"
    (body ++ ["return std::process::exit_status(code: 0_u8);"]))

def purses := DeclaredPlaces.purseDecl
def cell := "let cell = shared_new::<u64>(value: 3_u64);"
def share := "shared_share::<u64>(shared: cell)"
def choices := DeclaredPlaces.choiceDecl

def rangeElement := text ""
  ["let v = array_filled::<u64, 3>(value: 1_u64);", "let a = v[1_u64..3_u64][0_u64];", "let b = a;"]

def programs : List (String × String) := [
  ("slots of one name at two stages of a list", text (purses ++
      fnText "give_up(cell: &Shared<u64>, p: Purse, q: Purse) -> (c: u64, t: Token, h: Shared<u64>, n: u64) pure"
        ["return p.count, move p.token, " ++ share ++ ", q.count;"] ++
      fnText "both(cell: &Shared<u64>, p: Purse, b: Token) -> (t: Token, h: Shared<u64>, u: Token) pure"
        ["let q = Purse(count: 1_u64, token: move b);", "return move p.token, " ++ share ++ ", move q.token;"])
    [cell, "let p = make_purse(first: 6_u64);", "let q = make_purse(first: 7_u64);",
      "let (c, t, h, n) = give_up(cell: &cell, p: move p, q: move q);", "let m = t.number;"]),
  ("a call given a part and a count", text (purses ++
      fnText "pay(count: u64, token: Token) -> made: Token pure" ["return move token;"])
    ["let s = make_purse(first: 6_u64);", "let t = pay(count: s.count, token: move s.token);", "let n = t.number;"]),
  ("propagations", text (DeclaredPlaces.sumDecl ++ purses ++
      fnText "checked(n: u64) -> made: Sum pure" ["if n == 0_u64 {", "  let o = Overflow();", "  return Err(error: o);", "}", "return Ok(value: n);"] ++
      fnText "spend(token: Token) -> made: Sum pure" ["let n = token.number;", "return checked(n: n);"] ++
      fnText "attempt(n: u64) -> made: Sum pure" ["let s = make_purse(first: n);", "let v = propagate spend(token: move s.token);",
        "let c = checked(n: v);", "let w = propagate c;", "return Ok(value: w);"])
    ["let r = attempt(n: 6_u64);", "let y = match r {", "  Ok(value: v) => {", "    give v;", "  }", "  Err(error: o) => {",
      "    give 9_u64;", "  }", "}"]),
  ("a match on a call's result, delivering from arms", text choices
    ["let x = match choose(count: 6_u64) {", "  Missing() => {", "    give 7_u64;", "  }", "  Taken(amount: a, spare: b) => {",
      "    let z = a;", "    give z;", "  }", "}", "let y = x;"]),
  ("results joined where they are bound", text (purses ++ fnText "renew(n: u64) -> made: Token pure waits"
      ["return Token(number: n, mark: 1_u64);"])
    ["let a = spawn renew(n: 1_u64);", "let b = spawn renew(n: 2_u64);", "let x = a.number;", "let y = b.mark;"]),
  ("an atomic state beside a rebound reference", text ""
    [cell, "let c = 1_u64;", "let d = 2_u64;", "let r = &c;", "let q = r;", "let z = &d;", "for (i in 0_u64..2_u64) {",
      "  set r = &d;", "  atomic value = &cell when value^ == 3_u64 {", "    let e = q^;", "    set value^ = e;", "    set r^ = value^;",
      "  }", "}", "let f = z^;"]),
  ("a list bound and a struct taken apart in a loop", text (DeclaredPlaces.pairDecl ++
      fnText "halves(n: u64) -> (a: u64, b: Pair) pure" ["let p = Pair(left: n, right: 4_u64);", "return n, p;"])
    ["for (i in 0_u64..3_u64) {", "  let (a, p) = halves(n: i);", "  let Pair(left: l, right: m) = p;", "  let r = &p;",
      "  let s = &r^.left;", "  set s^ = m;", "}"]),
  ("an element of a range step", rangeElement)]

#eval show IO Unit from do
  let results := programs.map fun (what, text) => (what, compared text)
  let bad := results.filter fun (_, found) => found.isEmpty || found.any fun (meets, some_, wrong) => !meets || !some_ || !wrong.isEmpty
  unless bad.isEmpty do throw (IO.userError s!"the types of the roots: {bad.map (·.1)}")

/-! ## An element of a range step read at another type

No equation of the reading types a place that goes on after a range step, so
a reading may give it, and the binding that takes it, any type. The code reads
the element at the type the run has. -/

/-- The program `rangeElement` where the reading gives the element, `a` and `b` the
truth type: whether the equations hold, whether those of passed values do,
whether the code is formed, and the wrong roots of `main`. -/
def misread : Option (Bool × Bool × Bool × List (String × String)) := do
  let tree ← DeclaredPlaces.treeOf rangeElement
  let sp := DeclaredPlaces.declaredParams tree none
  let σ := sourceStateSettingOf (typeDeclsOf tree)
  let read := fun (e : Tree) => String.join (e.tokens.map (·.text))
  let sp := { sp with exprTy := fun f pos e =>
    if ["v[1_u64..3_u64][0_u64]", "a"].contains (read e) then some σ.truth else sp.exprTy f pos e }
  let src := readSource tree
  let f ← src.fn? "main"
  let c := Kernel.srcCode params sp src
  let (meets, _, bad) ← (wrong params sp src c srcDerives (given params sp src))[0]?
  return (meets, (passedEquations params sp src f).all fun (x, y) => x.isNone || same x y,
    (DeclaredPlaces.codeProblems params src c srcDerives).isEmpty, bad)

#eval show IO Unit from do
  unless misread == some (true, true, true, [("binding", binderName "a" [1]), ("binding", binderName "b" [2])]) do
    throw (IO.userError s!"the misread element: {misread}")

end RootTypes
