import Fixtures.FirstCaseCorners
import Fixtures.DeclaredPlaces
import Whitefoot.StateAcceptance

/-!
# More programs that leave an atomic block before its end (#1834)

Programs beside those of `LeavingAtomic.lean`, each where the edge out of the
block meets another form: a label that skips an inner loop, a loop inside the
block, a match's binders, a value initializer last in a loop, a moved part, a
result list, a handle bound in the block, a started call. `main` tells what
the draft gives by its status: 0 only where every value it reads is the one
expected. Each run is compared with its symbolic code at every step, and the
code goes on from every point, those of the paths not taken among them.

The statement completes on every edge out of the block [SHARE-2, SHARE-3];
the bindings of the block leave scope before it and the scopes around it
after, each owned value released once, innermost scope first and newest first
[STOR-3]; a delivery binds the nearest value initializer [GIVE-1]; a consumed
part ends its whole owner [WIN-3]; a started call is joined where WAIT-3 says.
-/

namespace LeavingAtomicTesting

open Kernel FirstCaseCorners

/-- The first case's parameters with a release of each handle named, by
function and binding, and the provisional operations, places, variants,
outcomes and part moves. -/
private def paramsOf (handles : List (String × String)) : RowParams :=
  { releasing handles with
    callee := fun src path =>
      match firstCaseParams.callee src path with
      | .unresolved _ => Fixture.callee src path
      | c => c
    operation := Fixture.params.operation
    subscript := Fixture.params.subscript
    outcome := Fixture.outcome
    step := Fixture.params.step
    remaining := Fixture.params.remaining }

private structure Trial where
  what : String
  text : String
  handles : List (String × String) := []

private def cellOfMain : String × String := ("main", binderName "cell" [0])

/-- `main` makes the object with the state 3, runs `body`, reads the state,
and ends with 0 where it is `state` and each binding named holds its number. -/
private def trial (what : String) (body : List String) (state : Nat) (holds : List (String × Nat) := [])
    (decls : String := "") (handles : List (String × String) := []) : Trial :=
  { what, handles := cellOfMain :: handles
    text := decls ++ textOf (["fn main() -> status: std::process::ExitStatus pure waits {",
      "  let cell = shared_new::<u64>(value: 3_u64);"] ++ body.map ("  " ++ ·) ++
      ["  let seen = 0_u64;", "  atomic value = &cell {", "    set seen = value^;", "  }"] ++
      (("seen", state) :: holds).flatMap (fun (x, n) =>
        [s!"  if {x} != {n}_u64 \{", "    return std::process::exit_status(code: 1_u8);", "  }"]) ++
      ["  return std::process::exit_status(code: 0_u8);", "}"]) }

private def Trial.failures (t : Trial) : List String :=
  match DeclaredPlaces.treeOf t.text with
  | none => [s!"{t.what}: the text derives no tree"]
  | some tree =>
    let src := readSource tree
    let prm := paramsOf (cellOfMain :: t.handles)
    let c := DeclaredPlaces.symOf tree none prm
    ((DeclaredPlaces.runProblems tree c prm).take 2 ++ DeclaredPlaces.codeProblems prm src c Fixture.srcDerives).map
      (s!"{t.what}: " ++ ·)

private def fnText (header : String) (body : List String) : String :=
  s!"fn {header} \{\n" ++ String.join (body.map ("  " ++ · ++ "\n")) ++ "}\n\n"

/-! ## Loops, arms and value initializers around and inside the block -/

private def taken := "let m = Taken(amount: 4_u64, spare: 2_u64);"

private def around : List Trial := [
  trial "a continue of the outer of two counted loops"
    ["let turns = 0_u64;", "for @outer (i in 0_u64..3_u64) {", "  let a = 1_u64;", "  for (j in 0_u64..2_u64) {",
     "    let b = 2_u64;", "    atomic value = &cell {", "      let c = 3_u64;", "      set value^ = value^ +wrap c;",
     "      if j == 0_u64 {", "        set turns = turns +wrap 1_u64;", "        continue @outer;", "      }", "    }", "  }", "}"]
    12 [("turns", 3)],
  trial "a continue of the inner of two counted loops"
    ["let turns = 0_u64;", "for @outer (i in 0_u64..2_u64) {", "  for (j in 0_u64..2_u64) {", "    atomic value = &cell {",
     "      set value^ = value^ +wrap 1_u64;", "      continue;", "    }", "  }", "  set turns = turns +wrap 1_u64;", "}"]
    7 [("turns", 2)],
  trial "a break past a counted loop, from an arm that binds"
    [taken, "let got = 0_u64;", "loop @out {", "  for (j in 0_u64..2_u64) {", "    atomic value = &cell {", "      match m {",
     "        Missing() => {", "        }", "        Taken(amount: a, spare: b) => {", "          set value^ = a;",
     "          set got = b;", "          break @out;", "        }", "      }", "    }", "  }", "}"]
    4 [("got", 2)] DeclaredPlaces.choiceDecl,
  trial "breaks of a loop inside the block, one of them past it"
    ["let n = 0_u64;", "loop @out {", "  atomic value = &cell {", "    loop {", "      set n = n +wrap 1_u64;",
     "      if n == 2_u64 {", "        break;", "      }", "      if n == 5_u64 {", "        break @out;", "      }", "    }",
     "    set value^ = n;", "  }", "}"]
    2 [("n", 5)],
  trial "a break of a loop last in the block"
    ["let n = 0_u64;", "loop {", "  if n == 2_u64 {", "    break;", "  }", "  atomic value = &cell {", "    loop {",
     "      set value^ = value^ +wrap 1_u64;", "      break;", "    }", "  }", "  set n = n +wrap 1_u64;", "}"]
    5 [("n", 2)],
  trial "a delivery inside the block to an initializer inside it, then one out"
    ["let x = if 1_u64 == 1_u64 {", "  atomic value = &cell {", "    let k = if value^ == 3_u64 {", "      give 6_u64;",
     "    } else {", "      give 7_u64;", "    }", "    set value^ = k;", "    give value^;", "  }", "} else {", "  give 1_u64;", "}"]
    6 [("x", 6)],
  trial "a guarded delivery to an initializer last in a counted loop"
    ["let total = 0_u64;", "for (i in 0_u64..2_u64) {", "  set total = total +wrap 1_u64;", "  let x = if i == 0_u64 {",
     "    atomic value = &cell when value^ == 3_u64 {", "      set value^ = 5_u64;", "      give value^;", "    }", "  } else {",
     "    give 1_u64;", "  }", "}"]
    5 [("total", 2)],
  trial "deliveries from both arms of a match in the block"
    [taken, "let x = if 1_u64 == 1_u64 {", "  atomic value = &cell {", "    match m {", "      Missing() => {", "        give 1_u64;",
     "      }", "      Taken(amount: a, spare: b) => {", "        set value^ = b;", "        give a;", "      }", "    }", "  }",
     "} else {", "  give 1_u64;", "}"]
    2 [("x", 4)] DeclaredPlaces.choiceDecl,
  trial "a break out of a value initializer's block"
    ["let n = 0_u64;", "loop {", "  let x = if n == 0_u64 {", "    give 1_u64;", "  } else {", "    atomic value = &cell {",
     "      set value^ = 8_u64;", "      break;", "    }", "  }", "  set n = x;", "}"]
    8 [("n", 1)],
  trial "a continue out of a value initializer's block"
    ["let n = 0_u64;", "for (i in 0_u64..3_u64) {", "  let x = if i == 1_u64 {", "    atomic value = &cell {",
     "      set value^ = 8_u64;", "      continue;", "    }", "  } else {", "    give 2_u64;", "  }", "  set n = n +wrap x;", "}"]
    8 [("n", 4)]]

#eval expectNone "edges out of an atomic block past loops, arms and initializers" (around.flatMap Trial.failures)

/-! ## Returns, moved parts and result lists -/

private def sameDecl := fnText "same(x: u64) -> made: u64 pure" ["return x;"]
private def idleDecl := fnText "idle() -> result: unit pure waits" ["return unit;"]
private def echoDecl := fnText "echo(x: u64) -> made: u64 pure waits" ["return x;"]
private def spendDecl := DeclaredPlaces.purseDecl ++
  fnText "spend(token: Token) -> made: u64 pure" ["let Token(number: n, ..) = move token;", "return n;"]
private def shareInto (call : String) := ["let handle = shared_share::<u64>(shared: &cell);", call]

private def returned : List Trial := [
  trial "a part delivered out of the block"
    ["let s = make_purse(first: 6_u64);", "let t = if 1_u64 == 1_u64 {", "  atomic value = &cell {", "    set value^ = 8_u64;",
     "    give move s.token;", "  }", "} else {", "  give Token(number: 1_u64, mark: 1_u64);", "}", "let n = t.number;"]
    8 [("n", 6)] DeclaredPlaces.purseDecl,
  trial "a part returned out of the block"
    (shareInto "let t = part_of(cell: move handle);" ++ ["let n = t.number;"])
    8 [("n", 6)] (DeclaredPlaces.purseDecl ++ fnText "part_of(cell: Shared<u64>) -> made: Token pure waits"
      ["let s = make_purse(first: 6_u64);", "atomic value = &cell {", "  let w = 8_u64;", "  set value^ = w;", "  return move s.token;", "}",
       "return Token(number: 1_u64, mark: 1_u64);"]) [("part_of", "cell")],
  trial "a call that takes a part, returned out of the block"
    (shareInto "let n = part_of(cell: move handle);")
    8 [("n", 6)] (spendDecl ++ fnText "part_of(cell: Shared<u64>) -> made: u64 pure waits"
      ["let s = make_purse(first: 6_u64);", "atomic value = &cell {", "  set value^ = 8_u64;", "  return spend(token: move s.token);", "}",
       "return 1_u64;"]) [("part_of", "cell")],
  trial "a result list returned out of the block"
    (shareInto "let (a, b) = both(cell: move handle);")
    7 [("a", 7), ("b", 4)] (fnText "both(cell: Shared<u64>) -> (a: u64, b: u64) pure waits"
      ["atomic value = &cell {", "  set value^ = 7_u64;", "  return value^, 4_u64;", "}", "return 1_u64, 1_u64;"]) [("both", "cell")],
  trial "a call's result returned out of the block after a start"
    (shareInto "let n = started(cell: move handle);")
    7 [("n", 5)] (sameDecl ++ idleDecl ++ fnText "started(cell: Shared<u64>) -> made: u64 pure waits"
      ["spawn idle();", "atomic value = &cell {", "  set value^ = 7_u64;", "  return same(x: 5_u64);", "}", "return 1_u64;"])
    [("started", "cell")],
  trial "a break out of the block after a start, then a return"
    (shareInto "let n = started(cell: move handle);")
    7 [("n", 5)] (idleDecl ++ fnText "started(cell: Shared<u64>) -> made: u64 pure waits"
      ["loop {", "  spawn idle();", "  atomic value = &cell {", "    set value^ = 7_u64;", "    break;", "  }", "}", "return 5_u64;"])
    [("started", "cell")],
  trial "a break out of the block past the binding of a started call"
    ["let n = 0_u64;", "loop {", "  let r = spawn echo(x: 5_u64);", "  set n = 1_u64;", "  atomic value = &cell {", "    set value^ = 7_u64;",
     "    break;", "  }", "}"]
    7 [("n", 1)] echoDecl,
  trial "a return from the second of two atomic statements in a loop"
    (shareInto "let n = twice(cell: move handle);")
    6 [("n", 5)] (fnText "twice(cell: Shared<u64>) -> made: u64 pure waits"
      ["loop {", "  atomic value = &cell {", "    set value^ = value^ +wrap 1_u64;", "  }", "  let old = 0_u64;",
       "  atomic value = &cell {", "    set old = value^;", "    if old == 5_u64 {", "      set value^ = 6_u64;", "      return old;",
       "    }", "  }", "}"]) [("twice", "cell")]]

#eval expectNone "values that leave an atomic block" (returned.flatMap Trial.failures)

/-! ## References and nested initializers

A delivery's receiver outlives the block and the statement [GIVE-1]; a
reference to a place outside the block stays usable after it [REF-2]. -/

private def ones := "let v = array_filled::<u64, 3>(value: 1_u64);"
private def markDecl := fnText "mark(part: &[u64]) -> made: u64 writes(part)" ["set part^[0_u64] = 9_u64;", "return 3_u64;"]

private def references : List Trial := [
  trial "a run delivered out of the block, then written"
    [ones, "let part = if 1_u64 == 1_u64 {", "  atomic value = &cell {", "    set value^ = 2_u64;", "    give &v[value^..3_u64];", "  }",
     "} else {", "  give &v[0_u64..1_u64];", "}", "set part^[0_u64] = 9_u64;", "let a = v[2_u64];", "let b = v[0_u64];"]
    2 [("a", 9), ("b", 1)],
  trial "a run delivered out of the block, then passed to a writer"
    [ones, "let part = if 1_u64 == 1_u64 {", "  atomic value = &cell {", "    give &v[1_u64..3_u64];", "  }",
     "} else {", "  give &v[0_u64..1_u64];", "}", "mark(part: part);", "let a = v[1_u64];", "let b = v[0_u64];"]
    3 [("a", 9), ("b", 1)] markDecl,
  trial "a reference to a field delivered out of the block, then written"
    ["let p = Pair(left: 1_u64, right: 2_u64);", "let x = if 1_u64 == 1_u64 {", "  atomic value = &cell {", "    give &p.left;", "  }",
     "} else {", "  give &p.right;", "}", "set x^ = 9_u64;", "let a = p.left;", "let b = p.right;"]
    3 [("a", 9), ("b", 2)] DeclaredPlaces.pairDecl,
  trial "a run formed and written in the block, left by a continue"
    [ones, "for (i in 0_u64..2_u64) {", "  atomic value = &cell {", "    let part = &v[i..3_u64];", "    set part^[0_u64] = value^;",
     "    set value^ = value^ +wrap 1_u64;", "    continue;", "  }", "}", "let a = v[0_u64];", "let b = v[1_u64];", "let c = v[2_u64];"]
    5 [("a", 3), ("b", 4), ("c", 1)],
  trial "a delivery through two initializers, last in a loop"
    ["let total = 0_u64;", "for (i in 0_u64..2_u64) {", "  let y = if i == 0_u64 {", "    let x = if i == 0_u64 {", "      atomic value = &cell {",
     "        set value^ = 4_u64;", "        give value^;", "      }", "    } else {", "      give 1_u64;", "    }", "    give x;", "  } else {",
     "    atomic value = &cell {", "      give value^;", "    }", "  }", "  set total = total +wrap y;", "}"]
    4 [("total", 8)],
  trial "a delivery past an inner initializer's block"
    ["let y = if 1_u64 == 1_u64 {", "  let k = 5_u64;", "  loop {", "    atomic value = &cell {", "      if value^ == 4_u64 {", "        give k;",
     "      }", "      set value^ = 4_u64;", "    }", "  }", "} else {", "  give 1_u64;", "}"]
    4 [("y", 5)]]

#eval expectNone "references and nested deliveries out of an atomic block" (references.flatMap Trial.failures)

/-! ## Handles released on the way out [STOR-3]

`leaves` holds a handle of the object bound outside the atomic statement and
one bound in its block. However it leaves the block, the inner handle is
released before the statement completes, the outer ones after it, newest
first, each once. -/

private def leaves (exit : List String) : Trial :=
  trial "" (shareInto "let r = leaves(cell: move handle, n: 0_u64);" ++
      ["let n = match r {", "  Ok(value: v) => {", "    give v;", "  }", "  Err(error: e) => {", "    give 5_u64;", "  }", "}"])
    7 [("n", 5)]
    (DeclaredPlaces.sumDecl ++ fnText "checked(n: u64) -> made: Sum pure"
        ["if n == 0_u64 {", "  let o = Overflow();", "  return Err(error: o);", "}", "return Ok(value: n);"] ++
      fnText "leaves(cell: Shared<u64>, n: u64) -> made: Sum pure waits"
        (["let outer = shared_share::<u64>(shared: &cell);", "loop {", "  atomic value = &cell {",
          "    let inner = shared_share::<u64>(shared: &outer);", "    set value^ = 7_u64;"] ++ exit.map ("    " ++ ·) ++
         ["  }", "}", "return Ok(value: 5_u64);"]))
    [("leaves", "cell"), ("leaves", binderName "outer" [0]), ("leaves", binderName "inner" [1, 0, 0, 0, 0])]

private def exits : List (String × List String) := [
  ("a break", ["break;"]),
  ("a return", ["return Ok(value: 5_u64);"]),
  ("a propagated failure", ["let v = propagate checked(n: n);"])]

private def consumes (x : String) (e : Event) : Bool :=
  match e.kind with
  | .access { kind := .consume, place := { root := .binding _ y, path := [] }, .. } => x == y
  | _ => false

private def completes (e : Event) : Bool :=
  match e.kind with
  | .atomicEnd _ => true
  | _ => false

#eval expectNone "handles released on an edge out of an atomic block" <|
  exits.flatMap fun (what, exit) =>
    let t := leaves exit
    let trace := traceOf (runText t.text (paramsOf t.handles))
    let (inner, outer) := (binderName "inner" [1, 0, 0, 0, 0], binderName "outer" [0])
    let times := (trace.filter (consumes inner)).length
    t.failures.map (what ++ ·) ++
      problem (times == 1) s!"{what}: the block's handle is released {times} times" ++
      problem ((trace.filter (consumes outer)).length == 1) s!"{what}: the outer handle is not released once" ++
      problem ((trace.filter (consumes "cell")).length == 1) s!"{what}: the parameter is not released once" ++
      problem (eventsInOrder trace [consumes inner, completes, consumes outer, consumes "cell"])
        s!"{what}: the releases and the completion are not in order"

end LeavingAtomicTesting
