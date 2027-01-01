import Fixtures.RootTypes

/-!
# The scope of a return, and the state there (#2124)

A return releases what is in scope, by the names the source gives, while the
edge it takes ends the roots the state has. So the state at each point of a
return has a root for each binding of the scope there: at a return inside a
loop, one after branches that declared bindings of their own, one inside an arm
of a match, and one inside an atomic statement, whose own binding has left the
scope at its later points.
-/

namespace ReturnScopes

open Kernel Fixture
open RootTypes hiding params

/-- The phases at which a return or a propagation has a row of its own. -/
def phases : List Nat := [0, 1, 4, 9, 11, 12, 13, 14, 17]

/-- For function `go` of a program: each point of a return or a propagation that
has a state, with the bindings in scope there and those the state has no root
for. -/
def points (text : String) : List ((SPos × Nat) × List String × List String) :=
  ((DeclaredPlaces.treeOf text).bind fun tree => do
    let src := readSource tree
    let c := DeclaredPlaces.symOf tree none RootTypes.params
    let f ← src.fn? "go"
    return (bodyPositions f.body).flatMap fun pos =>
      match posInfo f pos with
      | none => []
      | some pi =>
        if pi.stmt.prod == "return_stmt" || (propagated? pi.stmt).isSome then
          phases.filterMap fun phase => (stateAt c srcDerives { fn := "go", pos, phase }).map fun st =>
            let scope := returnScope posInfo f pi.stmt pos phase []
            ((pos, phase), scope, scope.filter fun x => (st.rootVer x).isNone)
        else []).getD []

/-- The points of a program with their scopes, where no binding is missing. -/
def scopes (text : String) : Option (List ((SPos × Nat) × List String)) :=
  let found := points text
  if found.all (·.2.2.isEmpty) then some (found.map fun (p, scope, _) => (p, scope)) else none

def go (header : String) (body : List String) (decls : String := "") : String :=
  text (decls ++ fnText header body) ["let done = 1_u64;"]

def looped := go "go(n: u64) -> made: u64 pure" ["let a = n;", "for (i in 0_u64..4_u64) {", "  let b = i;",
  "  if b == n {", "    let c = b;", "    return c;", "  }", "}", "return a;"]

def branched := go "go(n: u64) -> made: u64 pure" ["let a = n;", "if n == 0_u64 {", "  let b = 1_u64;", "  set a = b;",
  "} else {", "  let c = 2_u64;", "  set a = c;", "}", "return a;"]

def armed := go "go(n: u64) -> made: u64 pure" ["let c = choose(count: n);", "match c {", "  Missing() => {",
  "    return 0_u64;", "  }", "  Taken(amount: a, spare: b) => {", "    let d = b;", "    return d;", "  }", "}"] choices

def leaving := go "go(cell: Shared<u64>, n: u64) -> made: u64 pure waits" ["let a = n;", "atomic value = &cell {",
  "  let b = a;", "  return b;", "}", "return a;"]

def propagated := go "go(n: u64) -> made: Sum pure" ["let a = n;", "for (i in 0_u64..4_u64) {", "  let b = i;",
  "  let x = propagate checked(n: b);", "  let y = x;", "}", "return Ok(value: a);"]
  (DeclaredPlaces.sumDecl ++ fnText "checked(n: u64) -> made: Sum pure" ["return Ok(value: n);"])

def expect (what : String) (text : String) (wanted : List ((SPos × Nat) × List String)) : IO Unit :=
  unless scopes text == some wanted do
    throw (IO.userError s!"{what}: {repr (points text)}")

def b (x : String) (pos : SPos) : String := binderName x pos

#eval expect "a return in a loop" looped
  [(([1, 0, 1, 0, 1], 0), [b "c" [1, 0, 1, 0, 0], b "b" [1, 0, 0], b "i" [1, 0], hiddenName "upper" [1],
      hiddenName "lower" [1], b "a" [0], "n"]),
    (([2], 0), [b "a" [0], "n"])]
#eval expect "a return past branches" branched [(([2], 0), [b "a" [0], "n"])]
#eval expect "a return in an arm" armed
  [(([1, 0, 0], 0), [b "c" [0], "n"]),
    (([1, 1, 1], 0), [b "d" [1, 1, 0], b "b" [1, 1], b "a" [1, 1], b "c" [0], "n"])]
#eval expect "a return out of an atomic statement" leaving
  [(([1, 0, 1], 0), [b "b" [1, 0, 0], b "value" [1, 0], b "a" [0], "n", "cell"]),
    (([1, 0, 1], 9), [b "a" [0], "n", "cell"]), (([1, 0, 1], 12), [b "value" [1, 0], b "a" [0], "n", "cell"]),
    (([1, 0, 1], 13), [b "value" [1, 0], b "a" [0], "n", "cell"])]
#eval expect "a propagation in a loop" propagated
  (([0, 1].map fun phase => (([1, 0, 1], phase), [b "b" [1, 0, 0], b "i" [1, 0], hiddenName "upper" [1],
      hiddenName "lower" [1], b "a" [0], "n"])) ++ [(([2], 0), [b "a" [0], "n"])])

/-- A binding of a branch that has ended is no root where the branches meet. -/
def ended : Option Bool :=
  (DeclaredPlaces.treeOf branched).bind fun tree =>
    (stateAt (DeclaredPlaces.symOf tree none RootTypes.params) srcDerives { fn := "go", pos := [2], phase := 0 }).map fun st =>
      (st.rootVer (b "b" [1, 0, 0])).isNone

#guard ended == some true

end ReturnScopes
