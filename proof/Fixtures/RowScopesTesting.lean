import Fixtures.FirstCaseCorners
import Fixtures.DeclaredPlaces

/-!
# Scopes left through nested statements

`RowReleases.lean` pins the rows of single statements. These programs nest
them: assignments, counted loops, tests of a call's result, returns and result
lists inside one another, in atomic blocks and beside joins. The checks do
not read the scopes the rows compute. They read a binding's place in the
source off its name and hold each run to the draft's own sentences:

- a binding is live and in scope only where the block that declares it is
  entered and its declaration passed [STOR-3, REF-2];
- an edge releases innermost scope first, in reverse declaration order, and
  no binding twice [STOR-3];
- a return leaves nothing in its activation but the results it returns, one
  for each declared result [STOR-3, FN-1];
- each assignment over a live target releases one old value, before the
  releases of the edge, and one over a dead binding releases none [WIN-4]. The
  number of them is counted by hand from the program's text.

`main` ends with 0 only where the values it reads are those the draft gives.
-/

namespace RowScopesTesting

open Kernel FirstCaseCorners

/-! ## Where a binding is in scope, by its name -/

/-- The source name, or the table's own, before the position. -/
private def baseOf (x : String) : List Char := x.toList.takeWhile (· != '@')

/-- The numbers of the position after `@`; none for a parameter. -/
private def declaredAt (x : String) : List Nat :=
  let (done, cur) := (x.toList.dropWhile (· != '@')).foldl (init := (([] : List Nat), (none : Option Nat)))
    fun (done, cur) c =>
      if c.isDigit then (done, some (cur.getD 0 * 10 + (c.toNat - '0'.toNat)))
      else (done ++ cur.toList, none)
  done ++ cur.toList

private def within (q p : List Nat) : Bool := q.length < p.length && p.take q.length == q

/-- Whether a binding is in scope before the statement at `p`: a parameter
everywhere, a loop's capture inside the loop, a block's binder inside the
block, and a `let`'s after it in its block. No other binding of the table's
own outlives its statement. -/
private def visibleAt (x : String) (p : List Nat) : Bool :=
  let q := declaredAt x
  let base := String.ofList (baseOf x)
  if q.isEmpty then !base.startsWith "$old"
  else if base == "#lower" || base == "#upper" then within q p
  else if base.startsWith "#" then false
  else if q.length % 2 == 0 then within q p
  else q.length ≤ p.length && p.take (q.length - 1) == q.dropLast && q.getLast?.getD 0 < p.getD (q.length - 1) 0

/-- Whether position `a` comes at or after `b` in the text. -/
private def notBefore : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs => a > b || (a == b && notBefore as bs)

/-- Whether bindings are listed newest first. A temporary of a call's result
has no place in the draft's order and is left out. -/
private def newestFirst (xs : List String) : Bool :=
  let ps := (xs.filter fun x => !(String.ofList (baseOf x)).startsWith "#result").map declaredAt
  (ps.zip (ps.drop 1)).all fun (a, b) => notBefore a b

/-! ## A program and what fails of its run -/

private structure Trial where
  what : String
  decls : List String := []
  body : List String
  /-- The values `main` reads at its end. -/
  holds : List (String × Nat)
  /-- The assignments that displace a value, counted binders' updates included. -/
  olds : Nat
  /-- The bindings the program consumes, by function and source name. -/
  consumed : List (String × String) := []
  /-- The assignments over a dead binding. -/
  dead : List (String × SPos) := []

private def Trial.text (t : Trial) : String :=
  String.join t.decls ++ textOf (["fn main() -> status: std::process::ExitStatus pure waits {"] ++ t.body ++
    t.holds.flatMap (fun (x, n) =>
      [s!"if {x} != {n}_u64 \{", "return std::process::exit_status(code: 1_u8);", "}"]) ++
    ["return std::process::exit_status(code: 0_u8);", "}"])

/-- The types of these programs whose values have no copy. -/
private def moved (t : String) : Bool := ["Shared<u64>", "Token", "Purse"].contains t

/-- Every live own binding takes its release: all but references, which these
programs name `value`, and what the program consumes. -/
private def Trial.params (t : Trial) : RowParams :=
  { firstCaseParams with
    callee := fun src path =>
      match firstCaseParams.callee src path with
      | .unresolved _ => Fixture.callee src path
      | c => c
    outcome := Fixture.outcome
    step := Fixture.params.step
    arm := Fixture.params.arm
    remaining := Fixture.params.remaining
    release := fun pt act gone =>
      (gone.filter fun b =>
        let base := String.ofList (baseOf b)
        base != "value" && !t.consumed.contains (pt.fn, base)).map fun b => (Place.binding act b, firstCaseWalk)
    displaced := fun _ pt _ => some (if t.dead.contains (pt.fn, pt.pos) then .vacant else .held firstCaseWalk)
    copyResult := fun g i => (g.resultTypes[i]?).map (!moved ·)
    discarded := fun _ g => some (g.resultTypes.map fun _ => firstCaseWalk) }

private def namesOf (rs : List Root) (act : ActId) : List String :=
  rs.filterMap fun
    | .binding a x => if a == act then some x else none
    | _ => none

/-- The bindings of an activation that hold an own value. -/
private def alive (m : Machine SourcePt) (act : ActId) : List String :=
  namesOf (m.store.roots.filterMap fun (r, h) => match h with
    | .owned _ => some r
    | _ => none) act

/-- The bindings of an activation written so far whose scope has not ended. -/
private def open_ (m : Machine SourcePt) (act : ActId) : List String :=
  (namesOf (m.trace.toList.filterMap fun e => match e.kind with
    | .access { kind := .write, place := { root, path := [] }, .. } => some root
    | _ => none) act).eraseDups.filter fun x =>
      !m.endedBindings.contains (.binding act x) &&
        !["$old", "#ret", "#held", "#list"].any fun own => (String.ofList (baseOf x)).startsWith own

/-- How a problem of the order of a scope exit ends. -/
private def unordered := "not in order"

/-- What fails at the row each strand is about to run. -/
private def rowProblems (c : SourceCodeK) (m : Machine SourcePt) : List String :=
  if m.ended.isSome then [] else m.strands.flatMap fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      let at_ := s!"{f.point.fn} {f.point.pos} {f.point.phase}: "
      let live := alive m f.act
      let entered := if f.point.phase != 0 then [] else
        let late := live.filter (!visibleAt · f.point.pos)
        let unended := (open_ m f.act).filter (!visibleAt · f.point.pos)
        problem late.isEmpty s!"{at_}{late} live out of scope" ++
          problem unended.isEmpty s!"{at_}the scopes of {unended} have not ended"
      entered ++ match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .stuck why => [s!"{at_}stuck, {why}"]
      | .ok _ _ (.ret rs) =>
        let left := live.filter fun x => !(String.ofList (baseOf x)).startsWith "#ret"
        problem left.isEmpty s!"{at_}returns leaving {left}" ++
          problem (some rs.length == (c.source.fn? f.point.fn).map (·.results.length)) s!"{at_}returns {rs.length} values"
      | .ok _ _ (.scopeExit ends rel _) =>
        let ends := namesOf ends f.act
        let rel := namesOf (rel.map (·.1.root)) f.act
        let rest := if rel.head? == some displacedName then rel.drop 1 else rel
        problem (ends.eraseDups.length == ends.length && rel.eraseDups.length == rel.length)
            s!"{at_}ends {ends} or releases {rel} twice" ++
          problem (!rest.contains displacedName) s!"{at_}releases {rel}: an old value after a binding" ++
          problem (newestFirst ends && newestFirst rest) s!"{at_}ends {ends}, releases {rel}: {unordered}"
      | _ => []
    | _, _, _ => []

private def Trial.problemsUnder (t : Trial) (prm : RowParams) : List String :=
  match DeclaredPlaces.treeOf t.text with
  | none => ["the text derives no tree"]
  | some tree =>
    let c : SourceCodeK := { source := readSource tree, params := prm }
    let ms := picked c {} 4000 (Machine.start c)
    let last := ms.getLast?
    let olds := (last.map fun m => (m.trace.toList.filter fun e => match e.kind with
      | .access { kind := .consume, place := { root := .binding _ x, path := [] }, .. } => x == displacedName
      | _ => false).length).getD 0
    let objects := (last.map fun m => (m.objects.filter (·.2.live)).length).getD 0
    let run := some (Kernel.run c {} 4000)
    problem (endsWith run 0) (shown run) ++ problem (olds == t.olds) s!"{olds} old values released, not {t.olds}" ++
      problem (objects == 0) s!"{objects} objects live at the end" ++ (ms.flatMap (rowProblems c)).eraseDups

/-- What fails of a run, but for the order of its scope exits, which has a
check of its own below. -/
private def Trial.problems (t : Trial) : List String :=
  ((t.problemsUnder t.params).filter (!·.endsWith unordered)).map (s!"{t.what}: " ++ ·)

private def Trial.orderProblems (t : Trial) : List String :=
  ((t.problemsUnder t.params).filter (·.endsWith unordered)).map (s!"{t.what}: " ++ ·)

/-! ## The programs -/

private def sameFn := "fn same(x: u64, y: u64) -> r: Bool pure {\n  return x == y;\n}\n\n"
private def upFn := "fn up(x: u64) -> r: u64 pure {\n  return x +wrap 2_u64;\n}\n\n"
private def idleFn := "fn idle() -> r: unit pure waits {\n  return unit;\n}\n\n"
private def echoFn := "fn echo(x: u64) -> r: u64 pure waits {\n  return x;\n}\n\n"
private def pairFn := "fn pair(n: u64) -> (a: u64, b: u64) pure {\n  for (i in 0_u64..3_u64) {\n    let w = i;\n" ++
  "    if w == n {\n      return w, n +wrap 1_u64;\n    }\n  }\n  return 8_u64, 9_u64;\n}\n\n"
private def checkedFn := DeclaredPlaces.sumDecl ++ "fn checked(n: u64) -> made: Sum pure {\n  if n == 0_u64 {\n" ++
  "    let o = Overflow();\n    return Err(error: o);\n  }\n  return Ok(value: n);\n}\n\n"

private def loops : List Trial := [
  { what := "both continues and a break of two counted loops", holds := [("total", 12)], olds := 10
    body := ["let total = 0_u64;", "for @outer (i in 0_u64..3_u64) {", "  let a = i;", "  for (j in 0_u64..3_u64) {",
      "    let b = j;", "    if b == 2_u64 {", "      continue @outer;", "    }", "    if a == 1_u64 {", "      continue;", "    }",
      "    if a == 2_u64 {", "      break;", "    }", "    let c = b;", "    set total = total +wrap 1_u64;", "  }",
      "  set total = total +wrap 10_u64;", "}"] },
  { what := "a return out of two counted loops", holds := [("x", 5), ("y", 1)], olds := 10
    decls := ["fn find(n: u64) -> r: u64 pure {\n  let seed = 1_u64;\n  for (i in 0_u64..3_u64) {\n    let a = i;\n" ++
      "    for (j in 0_u64..2_u64) {\n      let b = j;\n      if b == n {\n        let w = a;\n        return w +wrap 5_u64;\n" ++
      "      }\n    }\n  }\n  return seed;\n}\n\n"]
    body := ["let x = find(n: 1_u64);", "let y = find(n: 7_u64);"] },
  { what := "endpoints evaluated once, and a loop that runs no iteration", holds := [("total", 2)], olds := 6
    body := ["let total = 0_u64;", "let hi = 2_u64;", "for (i in 0_u64..hi) {", "  set hi = 5_u64;",
      "  set total = total +wrap 1_u64;", "}", "for (i in 3_u64..1_u64) {", "  set total = 50_u64;", "}"] }]

private def tests : List Trial := [
  { what := "a call's truth tested, last in a loop", decls := [sameFn], holds := [("total", 1)], olds := 4
    body := ["let total = 0_u64;", "for (i in 0_u64..3_u64) {", "  let a = i;", "  if same(x: a, y: 1_u64) {", "    let w = a;",
      "    set total = total +wrap w;", "  }", "}"] },
  { what := "a chain of calls' truths, each arm another edge", decls := [sameFn], holds := [("total", 1)], olds := 3
    body := ["let total = 0_u64;", "for (i in 0_u64..5_u64) {", "  let a = i;", "  if same(x: a, y: 0_u64) {",
      "    set total = total +wrap 1_u64;", "  } else if same(x: a, y: 1_u64) {", "    continue;", "  } else {", "    break;", "  }", "}"] },
  { what := "empty arms on a call's result", decls := [DeclaredPlaces.choiceDecl], holds := [("total", 1)], olds := 3
    body := ["let total = 0_u64;", "for (i in 0_u64..2_u64) {", "  match choose(count: i) {", "    Missing() => {", "    }",
      "    Taken(amount: a, spare: b) => {", "    }", "  }", "}", "set total = 1_u64;"] },
  { what := "a value match on a call's result", decls := [DeclaredPlaces.choiceDecl], holds := [("total", 5)], olds := 4
    body := ["let total = 0_u64;", "for (i in 0_u64..2_u64) {", "  let v = match choose(count: i) {", "    Missing() => {",
      "      let z = 3_u64;", "      give z;", "    }", "    Taken(amount: a, spare: b) => {", "      give b;", "    }", "  }",
      "  set total = total +wrap v;", "}"] },
  { what := "a delivered call, then a break out of the initializer", decls := [sameFn, upFn], holds := [("got", 9)], olds := 3
    body := ["let got = 0_u64;", "loop {", "  let k = 4_u64;", "  let x = if same(x: got, y: 0_u64) {", "    set got = 1_u64;",
      "    give up(x: k);", "  } else {", "    let z = 9_u64;", "    set got = z;", "    break;", "  }", "  set got = x;", "}"] }]

private def calls : List Trial := [
  { what := "a call's result assigned at a block's end, then an update in place", decls := [upFn], holds := [("total", 5)], olds := 4
    body := ["let total = 0_u64;", "for (i in 0_u64..2_u64) {", "  let a = i;", "  set total = up(x: a);", "}",
      "set total = up(x: total);"] },
  { what := "a result list out of a loop, bound in a loop", decls := [pairFn], holds := [("total", 3)], olds := 5
    body := ["let total = 0_u64;", "for (k in 0_u64..2_u64) {", "  let (p, q) = pair(n: k);", "  set total = total +wrap q;", "}"] },
  { what := "a result list out of an atomic block in a loop, after a start", holds := [("p", 7), ("q", 1), ("r", 8), ("s", 9)], olds := 6
    decls := [idleFn, "fn pairs(cell: Shared<u64>, n: u64) -> (a: u64, b: u64) pure waits {\n  spawn idle();\n" ++
      "  for (i in 0_u64..2_u64) {\n    let w = i;\n    atomic value = &cell {\n      let z = value^;\n      if w == n {\n" ++
      "        return z, w;\n      }\n      set value^ = 7_u64;\n    }\n  }\n  return 8_u64, 9_u64;\n}\n\n"]
    body := ["let cell = shared_new::<u64>(value: 3_u64);", "let one = shared_share::<u64>(shared: &cell);",
      "let (p, q) = pairs(cell: move one, n: 1_u64);", "let two = shared_share::<u64>(shared: &cell);",
      "let (r, s) = pairs(cell: move two, n: 5_u64);"]
    consumed := [("main", "one"), ("main", "two")] },
  { what := "a call's result returned out of a loop, after a join", decls := [idleFn, upFn,
      "fn work(n: u64) -> r: u64 pure waits {\n  for (i in 0_u64..2_u64) {\n    let w = i;\n    spawn idle();\n    if w == n {\n" ++
      "      return up(x: w);\n    }\n  }\n  return up(x: 10_u64);\n}\n\n"]
    holds := [("x", 3), ("y", 12)], olds := 3
    body := ["let x = work(n: 1_u64);", "let y = work(n: 5_u64);"] },
  { what := "discarded results in an arm and an atomic block", decls := [sameFn, upFn, pairFn], holds := [("total", 1)], olds := 3
    body := ["let total = 0_u64;", "let cell = shared_new::<u64>(value: 3_u64);", "for (i in 0_u64..2_u64) {",
      "  if same(x: i, y: 1_u64) {", "    pair(n: 0_u64);", "  }", "}", "atomic value = &cell {", "  let k = 1_u64;", "  up(x: k);", "}",
      "set total = 1_u64;"] },
  { what := "an assignment last in an arm, before the block's join", decls := [echoFn], holds := [("total", 2)], olds := 4
    body := ["let total = 0_u64;", "for (i in 0_u64..2_u64) {", "  let r = spawn echo(x: i);", "  let w = 1_u64;", "  if w == 1_u64 {",
      "    set total = total +wrap 1_u64;", "  }", "}"] }]

/-- A call propagated in a loop, whose failure leaves the loop [ERR-3]. -/
private def propagated (start : List String) : Trial :=
  { what := s!"a call propagated in a loop{if start.isEmpty then "" else ", after a start"}", holds := [("a", 6), ("b", 9)], olds := 4
    decls := [idleFn, checkedFn, textOf (["fn chain(n: u64) -> made: Sum pure waits {"] ++ start ++ ["  let total = 0_u64;",
      "  for (i in 0_u64..2_u64) {", "    let w = i;", "    let v = propagate checked(n: n);", "    set total = total +wrap v;", "  }",
      "  return Ok(value: total);", "}", ""])]
    body := [("a", "3"), ("b", "0")].flatMap fun (x, n) => [s!"let {x} = match chain(n: {n}_u64) \{", "  Ok(value: v) => {", "    give v;",
      "  }", "  Err(error: e) => {", "    give 9_u64;", "  }", "}"] }

private def readBack (x : String) : List String :=
  ["let seen = 0_u64;", s!"atomic value = &{x} \{", "  set seen = value^;", "}"]

private def freshFn := "fn fresh(n: u64) -> made: Shared<u64> pure waits {\n  let h = shared_new::<u64>(value: n);\n  return move h;\n}\n\n"
private def eatFn := "fn eat(cell: Shared<u64>) -> r: unit pure waits {\n  return unit;\n}\n\n"

private def owners : List Trial := [
  { what := "handles displaced by a call's and an operation's", decls := [freshFn], holds := [("seen", 5)], olds := 6
    body := ["let h = shared_new::<u64>(value: 1_u64);", "for (i in 0_u64..2_u64) {", "  let w = i;", "  set h = fresh(n: w);", "}",
      "set h = shared_new::<u64>(value: 5_u64);"] ++ readBack "h"
    consumed := [("fresh", "h"), ("main", "#result")] },
  { what := "a handle displaced by another binding's", holds := [("seen", 2)], olds := 2
    body := ["let a = shared_new::<u64>(value: 1_u64);", "let b = shared_new::<u64>(value: 2_u64);", "set a = move b;"] ++ readBack "a"
    consumed := [("main", "b")] },
  { what := "a dead binding set again", decls := [eatFn], holds := [("seen", 4)], olds := 1
    body := ["let h = shared_new::<u64>(value: 1_u64);", "eat(cell: move h);", "set h = shared_new::<u64>(value: 4_u64);"] ++ readBack "h"
    consumed := [("main", "#result")], dead := [("main", [2])] },
  { what := "a part moved over a live target in a loop", decls := [DeclaredPlaces.purseDecl], holds := [("n", 6)], olds := 4
    body := ["let t = Token(number: 1_u64, mark: 1_u64);", "for (i in 0_u64..2_u64) {", "  let s = make_purse(first: 6_u64);",
      "  set t = move s.token;", "}", "let n = t.number;"]
    consumed := [("make_purse", "made_token"), ("main", "s")] }]

#eval expectNone "counted loops left by every edge" (loops.flatMap Trial.problems)
#eval expectNone "tests of a call's result" (tests.flatMap Trial.problems)
#eval expectNone "calls, result lists and joins" (calls.flatMap Trial.problems)
#eval expectNone "propagated calls" ([propagated [], propagated ["  spawn idle();"]].flatMap Trial.problems)
#eval expectNone "assignments over owners" (owners.flatMap Trial.problems)

-- Innermost scope first, a counted loop's captures with their loop: an edge
-- that leaves the loop from inside its body ends them before what is declared
-- outside the loop, as the loop's own exit does [STOR-3, GRAM-13].
#eval expectNone "scope exits in order" <|
  (loops ++ tests ++ calls ++ [propagated [], propagated ["  spawn idle();"]] ++ owners).flatMap Trial.orderProblems

/-! ## The checks find a fault -/

-- With no release at a scope's end, a binding outlives its scope; with every
-- target said to be dead, the old values, and a displaced handle's object, stay.
#eval expectNone "a missing release is found" <|
  (loops ++ owners).flatMap fun t =>
    problem ((t.problemsUnder { t.params with release := fun _ _ _ => [] }).any (·.endsWith "live out of scope") ||
        (t.problemsUnder { t.params with release := fun _ _ _ => [] }).any fun p => (p.splitOn "returns leaving").length > 1)
      s!"{t.what}: no scope's release is missed" ++
    problem (!(t.problemsUnder { t.params with displaced := fun _ _ _ => some .vacant }).isEmpty)
      s!"{t.what}: no old value is missed"

-- The order and the scopes are read as the draft states them.
#guard newestFirst [binderName "c" [1, 0, 2], binderName "i" [1, 0], hiddenName "upper" [1], hiddenName "lower" [1], "n"]
#guard !newestFirst [binderName "a" [0], binderName "b" [1]]
#guard visibleAt (binderName "a" [1, 0, 0]) [1, 0, 1, 0, 0] && !visibleAt (binderName "a" [1, 0, 0]) [1, 0, 0]
#guard !visibleAt (binderName "i" [1, 0]) [2] && !visibleAt (hiddenName "result" [0]) [1]

end RowScopesTesting
