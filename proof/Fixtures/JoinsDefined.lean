import Fixtures.FirstCaseCorners
import Fixtures.DeclaredPlaces
import Whitefoot.SourceSites

/-!
# Which contexts a point still owes a join (#1923)

`outstanding` reads off a function's body, at a point, the binding
statements' starting calls whose contexts are not joined yet [WAIT-3]. The
first check walks the source's edges from each function's entry, both ways
of every test, and compares it across each edge: a start adds its own call,
a join point removes its own, and nothing else changes it; a point that
leaves the function owes none. The second compares it with the machine: at
every machine of a run, the contexts each frame has not joined are the ones
its point gives.

The last checks hold what a proof that no join and no guard stops needs of
the code beside its rows: each code there stops with a reason the condition
it breaks would exclude.
-/

namespace JoinsDefined

open Kernel FirstCaseCorners

/-- The index a join site stands at in its block, its length at its end. -/
def siteIndex (body : List Tree) (b : SPos) (ss : List Tree) (s : Nat) (x : String) : Nat :=
  (siteKey ss (joinSiteOf body b ss s x)).getD ss.length

/-- The binding statements' starting calls that a point still owes a join:
those before it in its block and in each block around it whose join site lies
past it. At a join point (phases 5 and 6) control stands at the site: those
of the site joined before it are gone. -/
def outstanding (body : List Tree) (pos : SPos) (phase : Nat) : List SPos :=
  (enclosing pos ++ [pos]).flatMap fun q =>
    let b := q.dropLast
    let i := q.getLast?.getD 0
    match blockAt body b with
    | none => []
    | some ss =>
      let sites : List (Nat × Nat) := ss.zipIdx.filterMap fun (s, j) =>
        (spawnBinding? s).map fun (x, _) => (j, siteIndex body b ss j x)
      let here : Option Nat := if q == pos && (phase == 5 || phase == 6) then sites.lookup i else none
      let owed := sites.filter fun (j, k) =>
        match here with
        | some at' => (j < at' && at' < k) || (phase == 5 && k == at' && i ≤ j)
        | none => j < i && i < k
      owed.map fun (j, _) => b ++ [j]

private def sorted (xs : List String) : List String := (xs.toArray.qsort (· < ·)).toList

/-- The names of the bindings the owed contexts write. -/
def owedNames (body : List Tree) (pos : SPos) (phase : Nat) : List String :=
  sorted ((outstanding body pos phase).filterMap fun p =>
    ((stmtAt body p).bind spawnBinding?).map fun (x, _) => binderName x p)

/-! ## The programs -/

private def idle := "fn idle() -> result: unit pure waits {\n  return unit;\n}\n\n"
private def echo := "fn echo(x: u64) -> made: u64 pure waits {\n  return x;\n}\n\n"

private def body (decl : String) (lines : List String) : String :=
  idle ++ echo ++ decl ++ textOf (["fn main() -> status: std::process::ExitStatus pure waits {",
    "  let cell = shared_new::<u64>(value: 3_u64);", "  let n = 0_u64;"] ++ lines.map ("  " ++ ·) ++
    ["  return std::process::exit_status(code: 0_u8);", "}"])

private def fnOf (lines : List String) : List String × String :=
  (["let r = work(n: 1_u64);"], "fn work(n: u64) -> made: u64 pure waits {\n" ++ textOf (lines.map ("  " ++ ·)) ++ "}\n\n")

private def programs : List (String × String) := [
  ("two starts, one named by the other", body "" ["let a = spawn echo(x: 1_u64);", "let b = spawn echo(x: 2_u64);",
    "let c = spawn echo(x: a);", "set n = b;", "set n = c;"]),
  ("starts in nested blocks, outer ones owed inside", body "" ["let a = spawn echo(x: 1_u64);", "if n == 0_u64 {",
    "  let b = spawn echo(x: 2_u64);", "  if n == 1_u64 {", "    let c = spawn echo(x: 3_u64);", "  } else {",
    "    set n = 4_u64;", "  }", "}", "set n = 5_u64;", "set n = a;"]),
  ("an else-if chain", body "" ["let a = spawn echo(x: 1_u64);", "if n == 7_u64 {", "  let b = spawn echo(x: 2_u64);",
    "} else if n == 0_u64 {", "  let c = spawn echo(x: 3_u64);", "  set n = 1_u64;", "} else {", "  let d = spawn echo(x: 3_u64);", "}"]),
  ("a loop left by break and continue past starts", body "" ["let a = spawn echo(x: 1_u64);", "for @out (i in 0_u64..3_u64) {",
    "  let b = spawn echo(x: i);", "  loop {", "    let c = spawn echo(x: 9_u64);", "    set n = n +wrap 1_u64;",
    "    if n == 2_u64 {", "      break;", "    }", "    if n == 4_u64 {", "      continue @out;", "    }",
    "    if n == 6_u64 {", "      break @out;", "    }", "  }", "}"]),
  ("a break that stays inside the block of the start", body "" ["let a = spawn echo(x: 1_u64);", "loop {", "  set n = 2_u64;",
    "  break;", "}", "set n = 3_u64;"]),
  ("a loop whose body is only a start", body "" ["for (i in 0_u64..2_u64) {", "  let b = spawn echo(x: i);", "}"]),
  ("a delivery past starts", body "" ["let v = if n == 0_u64 {", "  let a = spawn echo(x: 1_u64);", "  let w = if n == 0_u64 {",
    "    let b = spawn echo(x: 2_u64);", "    give 1_u64;", "  } else {", "    give 2_u64;", "  }", "  set n = w;",
    "  give 1_u64;", "} else {", "  give 6_u64;", "}", "set n = v;"]),
  ("breaks out of an atomic block", body "" ["let a = spawn echo(x: 1_u64);", "loop {", "  let b = spawn echo(x: 2_u64);",
    "  atomic value = &cell {", "    set value^ = 4_u64;", "    if value^ == 4_u64 {", "      break;", "    }", "  }", "}"]),
  ("invariants about a join", body "" ["let a = spawn echo(x: 1_u64);", "invariant one: n == 0_u64;", "let b = spawn echo(x: a);",
    "invariant two: n == 0_u64;"])] ++
  ([("returns past starts", ["let a = spawn echo(x: 1_u64);", "if n == 0_u64 {", "  return 2_u64;", "}", "let b = spawn echo(x: 1_u64);",
      "loop {", "  let c = spawn echo(x: 1_u64);", "  if n == 1_u64 {", "    return n;", "  }", "}"]),
    ("a return in a function that starts a whole statement", ["let a = spawn echo(x: 1_u64);", "spawn idle();",
      "for (i in 0_u64..2_u64) {", "  spawn idle();", "  let b = spawn echo(x: 3_u64);", "}", "return echo(x: a);"]),
    ("a return out of an atomic block after both starts", ["let cell = shared_new::<u64>(value: 3_u64);",
      "let a = spawn echo(x: 1_u64);", "spawn idle();", "atomic value = &cell {", "  set value^ = 4_u64;", "  return value^;", "}",
      "return 1_u64;"])].map fun (what, lines) => let (use, decl) := fnOf lines; (what, body decl use))

private def released : List (String × String) :=
  [("main", binderName "cell" [0]), ("work", binderName "cell" [0])]

private def prm : RowParams :=
  { Fixture.params with
    release := fun pt act gone =>
      (gone.filter fun b => released.contains (pt.fn, b)).map fun b => (Place.binding act b, Owned.handles)
    callee := fun src path =>
      match firstCaseParams.callee src path with
      | .unresolved _ => Fixture.callee src path
      | c => c
    operation := fun row targs xs =>
      match firstCaseParams.operation row targs xs with
      | .ok v => .ok v
      | _ => Fixture.params.operation row targs xs
    readOnlyTarget := firstCaseParams.readOnlyTarget }

/-! ## Across the edges -/

/-- The points reached from `todo` by a source's edges, and what fails of
`outstanding` across them. -/
private def walk (next : SourcePt → List (SourcePt × Bool × Bool)) (body : List Tree) :
    Nat → List SourcePt → List SourcePt → List String → List SourcePt × List String
  | 0, _, seen, bad => (seen, "out of fuel" :: bad)
  | _, [], seen, bad => (seen, bad)
  | fuel + 1, pt :: todo, seen, bad =>
    if seen.contains pt then walk next body fuel todo seen bad
    else
      let now := outstanding body pt.pos pt.phase
      let es := next pt
      let found := es.flatMap fun (q, starts, leaves) =>
        let binds := ((stmtAt body pt.pos).bind spawnBinding?).isSome
        let want := if starts && binds then now ++ [pt.pos] else if pt.phase == 5 then now.filter (· != pt.pos) else now
        if leaves then problem now.isEmpty s!"{pt.pos} phase {pt.phase} leaves with {now} owed"
        else
          let got := outstanding body q.pos q.phase
          problem (got.all want.contains && want.all got.contains)
            s!"{pt.pos} phase {pt.phase} to {q.pos} phase {q.phase}: owes {got}, not {want}"
      walk next body fuel ((es.filter (!·.2.2)).map (·.1) ++ todo) (pt :: seen) (bad ++ found)

private def edgesProblems (tree : Tree) : List String :=
  let src := readSource tree
  let sp := DeclaredPlaces.declaredParams tree none
  src.fns.flatMap fun f =>
    let next := fun (pt : SourcePt) =>
      (symEdgesOf prm sp src f pt).map fun e => (e.dst, e.start.isSome, e.exit.isSome)
    let (seen, bad) := walk next f.body 4000 [entryOf f] [] []
    let starts := (f.positions.filter fun p => ((stmtAt f.body p).bind spawnBinding?).isSome)
    bad.map (s!"{f.name}: " ++ ·) ++ starts.flatMap fun p =>
      problem (seen.contains (sp' f.name p)) s!"{f.name}: the walk does not join {p}"
where sp' (fn : String) (p : SPos) : SourcePt := { fn, pos := p, phase := 5 }

/-! ## At the machines -/

private def frameProblems (src : Source) (m : Machine SourcePt) (waited : List StrandId) (f : Frame SourcePt) : List String :=
  match src.fn? f.point.fn with
  | none => [s!"no function {f.point.fn}"]
  | some g =>
    let kids := (waited ++ f.children).filterMap m.strand?
    let bound := kids.filterMap (·.resultTo)
    let want := (owedNames g.body f.point.pos f.point.phase).map (Place.binding f.act)
    problem (bound.length == want.length && want.all bound.contains && bound.all want.contains)
      s!"{f.point.fn} {f.point.pos} phase {f.point.phase}: {reprStr bound} against {reprStr want}" ++
    problem (bound.length == kids.length || startsWhole g.body) s!"{f.point.fn} holds a whole statement's start"

private def runProblems (src : Source) : List String :=
  let code : SourceCode := { source := src, params := prm }
  let ms := picked code {} 3000 (Machine.start code)
  -- A strand that waits at a join has taken the contexts off its running
  -- frame, whose point is still the join's.
  let bad := ms.flatMap fun m => m.strands.flatMap fun st =>
    let waited : List StrandId := match st.mode with | .joining ids _ _ => ids | _ => []
    st.frames.zipIdx.flatMap fun (f, i) => frameProblems src m (if i == 0 then waited else []) f
  let ended := (ms.getLast?.bind (·.ended)).isSome
  bad.take 3 ++ problem ended s!"the run does not end: {shown (some (Kernel.run code {} 3000))}"

#eval expectNone "the contexts a point owes a join" <|
  programs.flatMap fun (what, text) =>
    match treeOf text with
    | none => [s!"{what}: the text derives no tree"]
    | some tree => ((edgesProblems tree).take 3 ++ runProblems (readSource tree)).map (s!"{what}: " ++ ·)

/-! ## Codes that stop -/

/-- The reason a code's run stops for, over an environment. -/
private def stopReason {C : Type} [Code C SourcePt] (c : C) (env : Env) : String :=
  match Kernel.run c env 3000 with
  | .stopped stops _ => toString (stops.filterMap fun (_, s) => match s with | .stuck why => some why | _ => none)
  | .ended _ _ => "ended"
  | .outOfFuel _ => "out of fuel"

private def stopOf (text : String) (sites : List SourceSite) (env : Env := {}) : String :=
  match treeOf text with
  | some tree => stopReason ({ base := { source := readSource tree, params := prm }, sites } : SiteCode) env
  | none => "the text derives no tree"

/-- Two calls, the second of which borrows the binding of a started call, so
that the join stands between them [WAIT-3]. -/
private def joinBetween := body "fn note(x: u64) -> result: unit pure {\n  return unit;\n}\n\nfn look(x: &u64) -> result: unit pure {\n  return unit;\n}\n\n"
  ["let a = spawn echo(x: 1_u64);", "note(x: 2_u64);", "look(x: &a);"]

private def across : List SourceSite := [{ fn := "main", first := [3], count := 2 }]

/-- A guard whose row consumes a place. The draft refuses this program for
more than its guard: a `Bool` has copy, so [OWN-16] refuses the `move`. It
shows the reason such a row stops for. -/
private def movingGuard := body ""
  ["let t = 1_u64 == 1_u64;", "atomic value = &cell when move t {", "  set value^ = 1_u64;", "}"]

/-- A guard that moves a value whose type has no copy into a call. Of the
draft's rules only [SHARE-2] refuses it: a guard writes no path, and a
consumption is a write [EXEC-3]. -/
private def consumingGuard := body
  ("nocopy struct Token {\n  n: u64;\n}\n\n" ++
    "fn spent(token: Token) -> result: Bool pure {\n  return token.n == 0_u64;\n}\n\n")
  ["let t = Token(n: 1_u64);", "atomic value = &cell when spent(token: move t) {", "  set value^ = 1_u64;", "}"]

/-- A starting call of an operation, which [WAIT-3] refuses. -/
private def startedOperation := body "" ["let a = spawn array_filled::<u64, 3>(value: 1_u64);"]

private def stops (what text : String) (sites : List SourceSite) (want : String) (env : Env := {}) : List String :=
  let got := stopOf text sites env
  problem (got == want) s!"{what}: {got}"

-- The derived sites hold no such pair (`sitesOf` asks that one member follow
-- the other at once), so a proof over any listed sites has to ask it too.
#eval expectNone "codes whose joins or guards stop" <|
  stops "a site across a join, not taken" joinBetween across s!"[{whyReturnUnjoined}]" ++
  stops "a site across a join, taken" joinBetween across s!"[{whyReturnUnjoined}]" overlapTaken ++
  stops "the same program with no site" joinBetween [] "ended" ++
  stops "a guard that moves" movingGuard [] "[a guard that writes, consumes or claims]" ++
  stops "a started operation" startedOperation [] "[a join of a binding that no context this activation started writes]" ++
  problem (((sourceOf joinBetween).map (sitesOf prm)) == some []) "the judgment derives a site across the join"

/-- The payloads of what chapter 12's judgments refuse of a program, whose
shared state is a `u64` as the first case's is. -/
private def refused (text : String) : List String :=
  match sourceOf text with
  | none => ["the text derives no tree"]
  | some src => (sourceRejections prm src firstCaseTyping).map (·.payload)

-- Acceptance refuses the started operation [WAIT-3] and both guards, whose
-- `move` is a write [SHARE-2, EXEC-3].
#eval expectNone "what acceptance says of the codes that stop" <|
  let consumes := ["the guard writes the place that move t consumes; a guard only reads"]
  problem (refused startedOperation == ["its callee does not wait; call it without starting a strand"])
    s!"a started operation: {refused startedOperation}" ++
  problem (refused movingGuard == consumes) s!"a guard that moves: {refused movingGuard}" ++
  problem (refused consumingGuard == consumes) s!"a guard that moves into a call: {refused consumingGuard}"

end JoinsDefined
