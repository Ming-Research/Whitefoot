import Fixtures.DeclaredPlaces
import Fixtures.FirstCaseCorners
import Whitefoot.FirstCaseState

/-!
# Statement steps where two forms meet (#1785)

Programs beside those of `StatementStepsTesting.lean`: a result list, a
propagation, a started call, an exchange, a const arm or a made object inside
another form, at a changed subscript, through a reference or with a part moved
out. What a run holds is read off the specification: a call gives its results by
position [FN-1], a failure returns through every scope it is in [ERR-3, STOR-3],
a return joins what its activation started whether or not it started anything
[WAIT-3], an exchange writes each place's old value into the other, its
subscripts read before it [OP-11, REF-1], and a const label is the value its
item defines, in whatever order the items stand [GRAM-12, CONST-2].

Beside the comparison and `codeProblems`, each call of a program is recorded
and formed (`missingCalls`, `unformedCalls`), and `incompleteFlow` names the
source of every edge of the code that is taken away (`unnoticed`).
-/

namespace DeclaredPlaces.StatementStepsCorners

open Kernel Fixture

/-- A program, the bindings a release takes, what bindings of `main` hold in
its run, and values the state at a statement must not derive for a binding. -/
private structure Trial where
  what : String
  text : String
  owned : List String := []
  holds : List (String × SPos × Int) := []
  stale : List (SPos × String × Int) := []

/-- The sources of the edges of a code, each edge taken away alone, that
`incompleteFlow` does not name then. -/
private def unnoticedOf {σ : StateSetting} (prm : RowParams) (src : Source) (c : SrcCode σ)
    (derives : State σ → Obligation → Bool) : List String :=
  let states := Kernel.statesOf c derives
  let edges := (c.arrivals.flatMap fun (key, es) => es.map fun e => (key.1, e.choice)).eraseDups
  edges.filterMap fun (p, k) =>
    let c' := { c with arrivals := c.arrivals.map fun (key, es) =>
      (key, if key.1 == p then es.filter (·.choice != k) else es) }
    if (incompleteFlow prm src c' states).contains p then none
    else some s!"{p.fn} at {p.pos}, phase {p.phase}: its edge {k} is not missed"

/-- What fails of the calls a program's code records. -/
private def callProblems (prm : RowParams) (tree : Tree) : List String :=
  let src := readSource tree
  let d := typeDeclsOf tree
  let c := symOf tree none prm
  let missing := missingCalls prm (sourceParams src (fnInfos tree src d) d) src c
  (missing.map fun (p, g) => s!"{p.fn} at {p.pos}: the call of {g} is missing") ++
    (unformedCalls c (Kernel.statesOf c srcDerives)).map fun (p, g) => s!"{p.fn} at {p.pos}: the call of {g} is not formed"

private def Trial.failures (t : Trial) : List String :=
  let prm := releasing t.owned
  problems t.what t.text (prm := prm) ++ unfinished t.what t.text prm ++
    ((treeOf t.text).toList.flatMap fun tree =>
      (callProblems prm tree ++ unnoticedOf prm (readSource tree) (symOf tree none prm) srcDerives).map (s!"{t.what}: " ++ ·)) ++
    (t.holds.filterMap fun (x, pos, n) =>
      if endHolds t.text x pos n then none else some s!"{t.what}: {x} never holds {n}") ++
    t.stale.filterMap fun (pos, x, n) =>
      if (derivedValues t.text pos x [n]).isEmpty then none else some s!"{t.what}: the state at {pos} derives {x} = {n}"

private def report (what : String) (ts : List Trial) : IO Unit := do
  let bad := ts.flatMap Trial.failures
  unless bad.isEmpty do throw (IO.userError (what ++ ": " ++ " | ".intercalate bad))

private def fnText (header : String) (body : List String) : String :=
  s!"fn {header} \{\n" ++ String.join (body.map ("  " ++ · ++ "\n")) ++ "}\n\n"

private def waiting (decls : String) (body : List String) : String :=
  (program decls body).replace "ExitStatus pure {" "ExitStatus pure waits {"

private def keep := "let keep = Token(number: n, mark: 2_u64);"
private def renewDecl := fnText "renew(n: u64) -> made: u64 pure waits" ["return n;"]

/-! ## Result lists [FN-1] -/

private def lists : List Trial := [
  { what := "three results, the middle one owned"
    text := program (purseDecl ++ fnText "trio(n: u64) -> (a: u64, t: Token, c: u64) pure"
        ["let made = Token(number: n, mark: 2_u64);", "return 5_u64, move made, 9_u64;"])
      ["  let (a, t, c) = trio(n: 6_u64);", "  let x = t.number;", "  let y = c;", "  let z = a;"]
    holds := [("x", [1], 6), ("y", [2], 9), ("z", [3], 5)] },
  { what := "list holding a part, returned with a release", owned := ["keep"]
    text := program (purseDecl ++ fnText "split(purse: Purse, n: u64) -> (c: u64, t: Token) pure"
        [keep, "return n, move purse.token;"])
      ["  let s = make_purse(first: 6_u64);", "  let (c, t) = split(purse: move s, n: 3_u64);", "  let x = t.number;", "  let y = c;"]
    holds := [("x", [2], 6), ("y", [3], 3)] }] ++
  ([(6, 6, 4), (0, 1, 2)] : List (Nat × Int × Int)).flatMap (fun (n, y, z) => [
    { what := s!"lists returned from two places from {n}", owned := ["keep"], holds := [("y", [1], y), ("z", [2], z)]
      text := program (purseDecl ++ fnText "either(n: u64) -> (a: u64, b: u64) pure"
          ["if n == 0_u64 {", s!"  {keep}", "  return 1_u64, 2_u64;", "}", keep, "return n, 4_u64;"])
        [s!"  let (a, b) = either(n: {n}_u64);", "  let y = a;", "  let z = b;"] },
    { what := s!"list bound in a branch from {n}", holds := [("y", [3], y + z)]
      text := program (fnText "halves(n: u64) -> (a: u64, b: u64) pure" ["return n, 4_u64;"])
        [s!"  let n = {n}_u64;", "  let k = 3_u64;", "  if n == 6_u64 {", "    let (a, b) = halves(n: n);",
         "    set k = a +wrap b;", "  }", "  let y = k;"] }]) ++ [
  { what := "list returned after a start, with a release", owned := ["keep"]
    text := waiting (purseDecl ++ renewDecl ++ fnText "work(n: u64) -> (a: u64, b: u64) pure waits"
        [keep, "spawn renew(n: n);", "return n, 4_u64;"])
      ["  let (a, b) = work(n: 6_u64);", "  let y = a;", "  let z = b;"]
    holds := [("y", [1], 6), ("z", [2], 4)] },
  { what := "postconditions between results and a parameter"
    text := program ("fn near(n: u64) -> (a: u64, b: u64) pure contract {\n  requires n <= 4_u64;\n  ensures a == n;\n" ++
        "  ensures a <= b;\n} {\n  return n, 4_u64;\n}\n\n")
      ["  let (c, d) = near(n: 3_u64);", "  let y = c;", "  let z = d;", "  let w = z;"]
    holds := [("y", [1], 3), ("z", [2], 4)], stale := [([3], "z", 3)] }]

#eval report "result lists" lists

/-! ## Propagations [ERR-3] -/

private def resDecl := sumDecl ++ purseDecl ++ "nocopy enum Res {\n  Ok(value: Token);\n  Err(error: Overflowed);\n}\n\n" ++
  "nocopy struct Kept {\n  label: u64;\n  outcome: Res;\n}\n\n" ++
  fnText "checked(n: u64) -> made: Sum pure" ["if n == 0_u64 {", "  let o = Overflow();", "  return Err(error: o);", "}", "return Ok(value: n);"] ++
  fnText "tokened(n: u64) -> made: Res pure" ["if n == 0_u64 {", "  let o = Overflow();", "  return Err(error: o);", "}",
    "let t = Token(number: n, mark: 1_u64);", "return Ok(value: move t);"] ++
  fnText "keepsake(n: u64) -> made: Kept pure" ["let r = tokened(n: n);", "return Kept(label: 4_u64, outcome: move r);"] ++
  fnText "spend(token: Token) -> made: Sum pure" ["let n = token.number;", "return checked(n: n);"]

private def attempted (decls : String) (n : Nat) (body : List String) (waits : Bool := false) : String :=
  let text := program (resDecl ++ decls ++ fnText s!"attempt(n: u64) -> made: Sum pure{if waits then " waits" else ""}" body)
    [s!"  let r = attempt(n: {n}_u64);", "  let y = match r {", "    Ok(value: v) => {", "      give v;", "    }",
      "    Err(error: o) => {", "      give 9_u64;", "    }", "  }", "  let z = y;"]
  if waits then text.replace "ExitStatus pure {" "ExitStatus pure waits {" else text

private def done := ["let w = v +wrap 1_u64;", "return Ok(value: w);"]
private def spent := ["let w = v.number;", "return Ok(value: w);"]

/-- The body of a propagation, whether it starts a call, and its success's
payload from 6. -/
private def propagating : List (String × List String × Bool × Int) := [
  ("an owned binding", ["let c = tokened(n: n);", "let v = propagate move c;"] ++ spent, false, 6),
  ("an owned call", ["let v = propagate tokened(n: n);"] ++ spent, false, 6),
  ("an owned part", ["let s = keepsake(n: n);", "let v = propagate move s.outcome;"] ++ spent, false, 6),
  ("an owned part, with a release", [keep, "let s = keepsake(n: n);", "let v = propagate move s.outcome;"] ++ spent, false, 6),
  ("a call given a part, with a release", [keep, "let s = make_purse(first: n);", "let v = propagate spend(token: move s.token);"] ++ done,
    false, 7),
  ("a call, twice", [keep, "let u = propagate checked(n: n);", "let v = propagate checked(n: u);"] ++ done, false, 7),
  ("a call in a value initializer", [keep, "let x = if n <= 8_u64 {", "  let v = propagate checked(n: n);", "  give v;", "} else {",
    "  give 3_u64;", "}", "return Ok(value: x);"], false, 6),
  ("a call in an arm, with releases of two scopes", [keep, "let c = checked(n: 5_u64);", "match c {", "  Ok(value: a) => {",
    "    let held = Token(number: a, mark: 2_u64);", "    let v = propagate checked(n: n);", "    return Ok(value: v);", "  }",
    "  Err(..) => {", "  }", "}", "return Ok(value: 2_u64);"], false, 6),
  ("a binding in a loop that breaks", ["let c = checked(n: n);", "let t = 1_u64;", "loop {", "  let v = propagate c;", "  set t = v;",
    "  break;", "}", "return Ok(value: t);"], false, 6),
  ("a call after a start", ["spawn renew(n: n);", "let v = propagate checked(n: n);"] ++ done, true, 7),
  ("a binding after a start", ["let c = checked(n: n);", "spawn renew(n: n);", "let v = propagate c;"] ++ done, true, 7),
  ("an owned part after a start, with a release", [keep, "let s = keepsake(n: n);", "spawn renew(n: n);",
    "let v = propagate move s.outcome;"] ++ spent, true, 6),
  ("a call before a start", [keep, "let v = propagate checked(n: n);", "spawn renew(n: v);"] ++ done, true, 7)]

private def propagations : List Trial := propagating.flatMap fun (what, body, starts, y) =>
  ([(6, y), (0, 9)] : List (Nat × Int)).map fun (n, y) =>
    { what := s!"propagation of {what} from {n}", owned := ["keep", "held"], holds := [("z", [2], y)]
      text := attempted (if starts then renewDecl else "") n body starts }

#eval report "propagations" propagations

-- A propagation of a parameter's referent, and of an operation's outcome.
#eval report "propagations through a reference" (([(6, 6), (0, 9)] : List (Nat × Int)).map fun (n, y) =>
  { what := s!"propagation through a reference from {n}", holds := [("z", [2], y)]
    text := attempted (fnText "inner(s: &Sum) -> made: Sum reads(s)" ["let v = propagate s^;", "return Ok(value: v);"]) n
      ["let c = checked(n: n);", "return inner(s: &c);"] })

#eval show IO Unit from do
  let bad := (["18446744073709551615_u64", "1_u64"] : List String).flatMap fun other =>
    let text := attempted "" 6 [keep, s!"let v = propagate n +checked {other};", "return Ok(value: v);"]
    let ty := some (Whitefoot.Ty.named ["Sum"])
    let prm := releasing ["keep"]
    problems s!"propagated sum with {other}" text ty prm ++ (treeOf text).toList.flatMap fun tree =>
      codeProblems prm (readSource tree) (symOf tree ty prm) srcDerives ++ unnoticedOf prm (readSource tree) (symOf tree ty prm) srcDerives
  unless bad.isEmpty do throw (IO.userError ("propagated operations: " ++ " | ".intercalate bad))

/-! ## Calls started as whole statements [WAIT-3] -/

private def worked (n : Nat) (body : List String) : String :=
  waiting (purseDecl ++ renewDecl ++ fnText "eat(token: Token) -> made: u64 pure waits" ["return token.number;"] ++
    fnText "work(n: u64) -> made: u64 pure waits" body) [s!"  let x = work(n: {n}_u64);", "  let y = x;"]

private def starts : List Trial := ([(6, 6), (0, 3)] : List (Nat × Int)).flatMap fun (n, y) =>
  let trials : List Trial := [
    { what := s!"return before any start from {n}", text := worked n ["if n == 0_u64 {", "  return 3_u64;", "}", "spawn renew(n: n);", "return n;"] },
    { what := s!"start and return in a branch from {n}", owned := ["keep", "held"]
      text := worked n [keep, "if n == 0_u64 {", "  let held = Token(number: n, mark: 2_u64);", "  spawn renew(n: n);", "  return 3_u64;", "}",
        "return n;"] },
    { what := s!"start of a part, then a return with a release from {n}", owned := ["keep"]
      text := worked n [keep, "let s = make_purse(first: n);", "spawn eat(token: move s.token);", "if n == 0_u64 {", "  return 3_u64;", "}",
        "return n;"] },
    { what := s!"start in a loop left by a return from {n}", owned := ["keep"]
      text := worked n [keep, "for (i in 0_u64..2_u64) {", "  spawn renew(n: i);", "  if n == 0_u64 {", "    return 3_u64;", "  }", "}", "return n;"] },
    { what := s!"a bound and a whole start from {n}", owned := ["keep"]
      text := worked n [keep, "let t = spawn renew(n: n);", "spawn renew(n: n);", "let u = t;", "if u == 0_u64 {", "  return 3_u64;", "}", "return u;"] },
    { what := s!"start before a returned part's call from {n}", owned := ["keep"]
      text := worked (if n == 0 then 3 else n) [keep, "let s = make_purse(first: n);", "spawn renew(n: n);", "return eat(token: move s.token);"] }]
  trials.map fun t => { t with holds := [("y", [1], y)] }

#eval report "starts" starts

/-! ## The exchange [OP-11] -/

private def swapped (first second : String) := s!"  swap(first: {first}, second: {second});"
private def pair := "  let p = Pair(left: 1_u64, right: 2_u64);"
private def array := ["  let v = array_filled::<u64, 3>(value: 1_u64);", "  set v[1_u64] = 7_u64;", "  set v[2_u64] = 2_u64;"]
private def looped (n : Nat) (body : List String) := [s!"  for (i in 0_u64..{n}_u64) \{"] ++ body.map ("  " ++ ·) ++ ["  }"]
private def reads (x y : String) := [s!"  let y = {x};", s!"  let z = {y};", "  let w = z;"]
private def flipDecl := "fn flip(p: &Pair) -> made: u64 writes(p.left), writes(p.right) {\n" ++
  "  swap(first: &p^.left, second: &p^.right);\n  return 3_u64;\n}\n\n"
private def tradeDecl := "fn trade(a: &u64, b: &u64) -> made: unit writes(a), writes(b) {\n" ++
  "  let keep = Token(number: 1_u64, mark: 2_u64);\n  return swap(first: a, second: b);\n}\n\n"

/-- What the places read at the statements `i` and `i + 1` hold, and that
neither is still derived to hold what the other held. -/
private def crossed (what : String) (decls : String) (i : Nat) (body : List String) (y z : Int := 0) : Trial :=
  let (y, z) := if y == 0 then (2, 1) else (y, z)
  { what, text := program decls body, holds := [("y", [i], y), ("z", [i + 1], z)]
    stale := if y == z then [] else [([i + 1], "y", z), ([i + 2], "z", y)] }

private def exchanges : List Trial := [
  crossed "fields of a referent" (pairDecl ++ flipDecl) 2 ([pair, "  flip(p: &p);"] ++ reads "p.left" "p.right"),
  crossed "fields of a referent, called in a loop" (pairDecl ++ flipDecl) 2 ([pair] ++ looped 3 ["  flip(p: &p);"] ++ reads "p.left" "p.right"),
  { crossed "an exchange returned with a release" (pairDecl ++ purseDecl ++ tradeDecl) 2
      ([pair, "  trade(a: &p.left, b: &p.right);"] ++ reads "p.left" "p.right") with owned := ["keep"] },
  crossed "an exchange assigned" pairDecl 3 ([pair, "  let u = unit;", "  set u = swap(first: &p.left, second: &p.right);"] ++
    reads "p.left" "p.right"),
  crossed "elements at bindings" "" 6 (array ++ ["  let i = 0_u64;", "  let j = 2_u64;", swapped "&v[i]" "&v[j]"] ++ reads "v[0_u64]" "v[2_u64]"),
  crossed "elements at equal bindings" "" 6 (array ++ ["  let i = 2_u64;", "  let j = 2_u64;", swapped "&v[i]" "&v[j]"] ++
    reads "v[2_u64]" "v[0_u64]"),
  -- The subscript is read before the exchange that changes it [REF-1].
  { what := "an element and its subscript", holds := [("y", [5], 0), ("z", [6], 1), ("w", [7], 7)], stale := [([6], "y", 1), ([7], "z", 0)]
    text := program "" (array ++ ["  let k = 0_u64;", swapped "&v[k]" "&k", "  let y = v[0_u64];", "  let z = k;", "  let w = v[k];",
      "  let e = w;"]) },
  { what := "an element and its subscript in a loop", holds := [("y", [5], 1), ("z", [6], 0)]
    text := program "" (array ++ ["  let k = 0_u64;"] ++ looped 2 [swapped "&v[0_u64]" "&k"] ++ ["  let y = v[0_u64];", "  let z = k;"]) },
  { what := "elements at a loop's binder", holds := [("y", [4], 2), ("z", [5], 1), ("w", [6], 7)]
    text := program "" (array ++ looped 3 [swapped "&v[i]" "&v[0_u64]"] ++ ["  let y = v[0_u64];", "  let z = v[1_u64];", "  let w = v[2_u64];"]) },
  crossed "payload fields" choiceDecl 2 (["  let m = Taken(amount: 1_u64, spare: 2_u64);", swapped "&m.Taken.amount" "&m.Taken.spare"] ++
    reads "m.Taken.amount" "m.Taken.spare"),
  { what := "payload fields below an arm's binders", holds := [("k", [1], 1), ("y", [3], 2), ("z", [4], 1)]
    text := program choiceDecl ["  let m = Taken(amount: 1_u64, spare: 2_u64);", "  let k = 0_u64;", "  match m {", "    Missing() => {", "    }",
      "    Taken(amount: a, spare: b) => {", "      swap(first: &m.Taken.amount, second: &m.Taken.spare);", "      set k = a;", "    }", "  }",
      "  let y = m.Taken.amount;", "  let z = m.Taken.spare;"] },
  crossed "a place read through an earlier reference" pairDecl 3 ([pair, "  let r = &p.left;", swapped "&p.left" "&p.right"] ++
    reads "r^" "p.right"),
  crossed "one place twice, through a reference" pairDecl 3 ([pair, "  let r = &p.left;", swapped "r" "&p.left"] ++ reads "p.right" "p.left"),
  crossed "whole structs, a field read" pairDecl 3 ([pair, "  let q = Pair(left: 2_u64, right: 1_u64);", swapped "&p" "&q"] ++
    reads "p.left" "q.left"),
  crossed "under a condition on a place" pairDecl 2 ([pair, "  if p.left == 1_u64 {", "    swap(first: &p.left, second: &p.right);", "  }"] ++
    reads "p.left" "p.right")] ++
  ([(3, 5, 2, 1), (4, 1, 5, 2)] : List (Nat × Int × Int × Int)).flatMap fun (k, e, o, q) =>
    let either := [pair, s!"  let k = {k}_u64;", "  let q = 5_u64;", "  let x = if k == 3_u64 {", "    give &p.left;", "  } else {",
      "    give &p.right;", "  }"]
    let after := ["  let e = p.left;", "  let o = p.right;", "  let y = q;", "  let w = y;"]
    [{ what := s!"an exchange through a delivered reference from {k}", holds := [("e", [5], e), ("o", [6], o), ("y", [7], q)]
       stale := [([8], "y", 5)], text := program pairDecl (either ++ [swapped "x" "&q"] ++ after) },
     { what := s!"an exchange through a delivered reference in a loop from {k}", holds := [("e", [5], e), ("o", [6], o), ("y", [7], q)]
       stale := [([8], "y", 5)], text := program pairDecl (either ++ looped 3 [swapped "&q" "x"] ++ after) }]

#eval report "exchanges" exchanges

/-! ### Exchanged places a loop's header lists [OP-11, STATE-5]

An exchange in a loop changes both of its places, wherever they lie and
however they are reached, and no other place. -/

private def outerDecl := pairDecl ++ "struct Outer {\n  a: Pair;\n  b: Pair;\n}\n\n"
private def outer := ["  let m = Pair(left: 1_u64, right: 5_u64);", "  let n = Pair(left: 2_u64, right: 6_u64);", "  let o = Outer(a: m, b: n);"]
private def rowDecl := "struct Row {\n  used: u64;\n  cells: Array<u64, 3>;\n}\n\n"
private def row := array ++ ["  let r = Row(used: 0_u64, cells: v);"]

/-- A trial with the statement of its loop and what the header there lists. -/
private def listing : List (Trial × SPos × List (String × List String)) := [
  (crossed "fields of nested structs in a loop" outerDecl 4
      (outer ++ looped 3 [swapped "&o.a.left" "&o.b.left"] ++ reads "o.a.left" "o.b.left"),
    [3], [(binderName "o" [2], [".a", ".left"]), (binderName "o" [2], [".b", ".left"])]),
  (crossed "a sibling field after nested exchanges" outerDecl 4
      (outer ++ looped 3 [swapped "&o.a.left" "&o.b.left"] ++ reads "o.a.right" "o.b.right") 5 6,
    [3], [(binderName "o" [2], [".a", ".left"]), (binderName "o" [2], [".b", ".left"])]),
  (crossed "nested structs whole in a loop" outerDecl 4
      (outer ++ looped 3 [swapped "&o.a" "&o.b"] ++ reads "o.a.left" "o.b.left"),
    [3], [(binderName "o" [2], [".a"]), (binderName "o" [2], [".b"])]),
  (crossed "elements below a field in a loop" rowDecl 5
      (row ++ looped 3 [swapped "&r.cells[r.used]" "&r.cells[2_u64]"] ++ reads "r.cells[0_u64]" "r.cells[2_u64]"),
    [4], [(binderName "r" [3], [".cells", "[*]"])]),
  (crossed "references formed before the loop" pairDecl 4
      ([pair, "  let r = &p.left;", "  let t = &p.right;"] ++ looped 3 [swapped "r" "t"] ++ reads "p.left" "p.right"),
    [3], [(binderName "p" [0], [".left"]), (binderName "p" [0], [".right"])]),
  (crossed "references formed in the loop" pairDecl 2
      ([pair] ++ looped 3 ["  let r = &p.left;", "  let t = &p.right;", swapped "r" "t"] ++ reads "p.left" "p.right"),
    [1], [(binderName "p" [0], [".left"]), (binderName "p" [0], [".right"])]),
  (crossed "a field below a reference in a loop" pairDecl 3
      ([pair, "  let r = &p;"] ++ looped 3 [swapped "&r^.left" "&r^.right"] ++ reads "p.left" "p.right"),
    [2], [(binderName "p" [0], [".left"]), (binderName "p" [0], [".right"])]),
  (crossed "an exchange in a loop in a loop" pairDecl 2
      ([pair] ++ looped 3 ["  for (j in 0_u64..1_u64) {", "  " ++ swapped "&p.left" "&p.right", "  }"] ++ reads "p.left" "p.right"),
    [1], [(binderName "p" [0], [".left"]), (binderName "p" [0], [".right"])]),
  (crossed "an exchange in one iteration of three" pairDecl 2
      ([pair] ++ looped 3 ["  if i == 1_u64 {", "  " ++ swapped "&p.left" "&p.right", "  }"] ++ reads "p.left" "p.right"),
    [1], [(binderName "p" [0], [".left"]), (binderName "p" [0], [".right"])]),
  (crossed "an exchange bound in a loop" pairDecl 2
      ([pair] ++ looped 3 ["  let u = swap(first: &p.left, second: &p.right);"] ++ reads "p.left" "p.right"),
    [1], [(binderName "p" [0], [".left"]), (binderName "p" [0], [".right"])]),
  (crossed "an exchange delivered in a loop" pairDecl 2
      ([pair] ++ looped 3 ["  let u = if i <= 2_u64 {", "    give swap(first: &p.left, second: &p.right);", "  } else {", "    give unit;", "  }"] ++
        reads "p.left" "p.right"),
    [1], [(binderName "p" [0], [".left"]), (binderName "p" [0], [".right"])]),
  -- A step that leaves the loop writes nothing for its header.
  (crossed "an exchange before the loop is left" pairDecl 2
      ([pair, "  loop {", "  " ++ swapped "&p.left" "&p.right", "    break;", "  }"] ++ reads "p.left" "p.right"),
    [1], [])]

#eval report "exchanged places in loops" (listing.map (·.1))

#eval show IO Unit from do
  let bad := listing.filterMap fun (t, loop, places) =>
    let got := headerWrites t.text loop
    if got.any fun ws => ws.length == places.length && places.all ws.contains then none
    else some s!"{t.what}: the header lists {got}, not {places}"
  unless bad.isEmpty do throw (IO.userError ("exchanged places at a header: " ++ " | ".intercalate bad))

/-! ## Arms labelled by a const [GRAM-12, CONST-2] -/

private def constArms : List Trial :=
  let decls := "const fifth: i64 = fourth;\n\nconst fourth: i64 = third;\n\nconst third: i64 = -3_i64;\n\nconst mark: u8 = 'a'_u8;\n\nconst low: u64 = 3_u64;\n\n"
  let armed := fun (scrutinee : String) (a b : String) (_ : Nat) (before : List String) =>
    program (decls ++ fnText "same(n: u64) -> made: u64 pure" ["return n;"])
      (["  let e = 0_u64;"] ++ before ++ [s!"  match {scrutinee} \{", s!"    {a} => \{", "      set e = 1_u64;", "    }", s!"    {b} => \{",
        "      set e = 2_u64;", "    }", "    else => {", "      set e = 5_u64;", "    }", "  }", "  let y = e;"])
  let trial := fun (what text : String) (at_ : Nat) (y : Int) => ({ what, text, holds := [("y", [at_], y)] } : Trial)
  ([("-3_i64", 1), ("4_i64", 2), ("3_i64", 5)] : List (String × Int)).map (fun (k, y) =>
    trial s!"signed const named before it is declared, from {k}" (armed "k" "fifth" "4_i64" 3 [s!"  let k = {k};"]) 3 y) ++
  ([("97_u8", 2), ("98_u8", 1), ("99_u8", 5)] : List (String × Int)).map (fun (k, y) =>
    trial s!"character const after a literal arm, from {k}" (armed "k" "'b'_u8" "mark" 3 [s!"  let k = {k};"]) 3 y) ++
  ([(3, 1), (4, 2), (5, 5)] : List (Nat × Int)).flatMap (fun (k, y) => [
    trial s!"const arm on a call's result, from {k}" (armed s!"same(n: {k}_u64)" "low" "4_u64" 2 []) 2 y,
    trial s!"const arms in a loop, from {k}" (program decls ["  let e = 0_u64;", s!"  let k = {k}_u64;", "  loop {", "    match k {",
      "      low => {", "        set e = 1_u64;", "        break;", "      }", "      4_u64 => {", "        set e = 2_u64;", "        break;", "      }",
      "      else => {", "        set e = 5_u64;", "      }", "    }", "    break;", "  }", "  let y = e;"]) 3 y])

#eval report "const arms" constArms

/-! ## Objects made outside a binding [EXEC-2] -/

private structure Made where
  what : String
  text : String
  handles : List (String × String)

private def made (what decls : String) (body : List String) (handles : List (String × String)) (waits : Bool := false) : Made :=
  { what, handles
    text := decls ++ s!"fn main() -> status: std::process::ExitStatus pure{if waits then " waits" else ""} \{\n  let k = 3_u64;\n" ++
      String.join (body.map ("  " ++ · ++ "\n")) ++ "  return std::process::exit_status(code: 0_u8);\n}\n" }

private def Made.failures (t : Made) : List String :=
  (match treeOf t.text with
    | none => ["the text derives no tree"]
    | some tree =>
      let src := readSource tree
      let prm := FirstCaseCorners.releasing t.handles
      let c := srcCode prm (stateParamsOf prm src) src
      (runProblemsOf { source := src, params := prm }
        ({ src, sym := c, derives := firstCaseDerives, hist := ValidityDigest.ofTrace, referent := referentBinding } :
          FactsSpec firstCaseStateSetting)).take 2 ++
        codeProblems prm src c firstCaseDerives ++ unnoticedOf prm src c firstCaseDerives).map (s!"{t.what}: " ++ ·)

private def newCell (n : String) := s!"shared_new::<u64>(value: {n})"
private def shareOf (x : String) := s!"shared_share::<u64>(shared: &{x})"
private def named (x : String) := [s!"atomic s = &{x} \{", "  set s^ = 5_u64;", "}"]
private def inMain (xs : List (String × SPos)) : List (String × String) := xs.map fun (x, p) => ("main", binderName x p)

private def objects : List Made := [
  made "object returned after a start, with a release" (renewDecl ++ fnText "fresh(n: u64) -> made: Shared<u64> pure waits"
      [s!"let keep = {newCell "n"};", "spawn renew(n: n);", s!"return {newCell "n"};"])
    (["let cell = fresh(n: k);"] ++ named "cell") (("fresh", binderName "keep" [0]) :: inMain [("cell", [1])]) true,
  made "handle returned from a branch" (fnText "fresh(n: u64) -> made: Shared<u64> pure"
      [s!"let keep = {newCell "n"};", "if n == 3_u64 {", s!"  return {shareOf "keep"};", "}", s!"return {newCell "n"};"])
    (["let cell = fresh(n: k);"] ++ named "cell") (("fresh", binderName "keep" [0]) :: inMain [("cell", [1])]),
  made "object assigned in a loop" ""
    ([s!"let cell = {newCell "0_u64"};", "for (i in 0_u64..3_u64) {", "  let other = move cell;", s!"  set cell = {newCell "i"};", "}"] ++
      named "cell") (inMain [("cell", [1]), ("other", [2, 0, 0])]),
  made "handle assigned in a loop" ""
    ([s!"let cell = {newCell "0_u64"};", s!"let twin = {newCell "0_u64"};", "for (i in 0_u64..3_u64) {", "  let other = move twin;",
      s!"  set twin = {shareOf "cell"};", "}"] ++ named "twin" ++ named "cell") (inMain [("cell", [1]), ("twin", [2]), ("other", [3, 0, 0])]),
  made "object delivered from a nested initializer" ""
    (["let cell = if k == 3_u64 {", "  let inner = if k == 4_u64 {", s!"    give {newCell "k"};", "  } else {", s!"    give {newCell "2_u64"};", "  }",
      s!"  give {shareOf "inner"};", "} else {", s!"  give {newCell "1_u64"};", "}"] ++ named "cell")
    (inMain [("cell", [1]), ("inner", [1, 0, 0])])]

#eval show IO Unit from do
  let bad := objects.flatMap Made.failures
  unless bad.isEmpty do throw (IO.userError ("made objects: " ++ " | ".intercalate bad))

/-! ## A result list beside shared objects [FN-1] -/

/-- The points `incompleteFlow` names in a program of the first concurrent
case's setting. -/
private def Made.flow (t : Made) : List SourcePt :=
  (treeOf t.text).toList.flatMap fun tree =>
    let src := readSource tree
    let prm := FirstCaseCorners.releasing t.handles
    let c := srcCode prm (stateParamsOf prm src) src
    incompleteFlow prm src c (Kernel.statesOf c firstCaseDerives)

-- What a call of a function of several results gives is no value of its first
-- result's type. Either the setting types the list and the run compares, or the
-- code has no edge there and `incompleteFlow` names the point.
#eval show IO Unit from do
  let bad := (["u64", "u8"] : List String).flatMap fun ty =>
    let t := made s!"result list of u64 and {ty}" (fnText s!"halves(n: u64) -> (a: u64, b: {ty}) pure" [s!"return n, 4_{ty};"])
      ["let (a, b) = halves(n: k);", "let y = b;"] []
    if t.flow.isEmpty then t.failures.map (· ++ ", and no point is named") else []
  unless bad.isEmpty do throw (IO.userError ("lists beside objects: " ++ " | ".intercalate bad))

end DeclaredPlaces.StatementStepsCorners
