import Fixtures.FirstCaseStates
import Fixtures.FirstCaseCorners
import Fixtures.DeclaredPlaces
import Whitefoot.StateAcceptance

/-!
# Leaving an atomic block before its end [SHARE-2, SHARE-3, GIVE-1, STOR-3]

A `break`, a `continue`, a delivery or a `return` out of an atomic block
evaluates its value and ends the block's bindings, completes the statement,
then ends the statement's binding and the scopes around it (`Rows.lean`,
phases 12 to 14). Each program here runs to the status its text gives by the
draft, and the symbolic code covers every machine of the run, under the
first case's typing.

Two executions of one program have a context that waits for the object. In
the second the root context stands just after the completion while the
context changes the state. The state table must then no longer have the
object's state: two controls that keep it, one without the scope end and one
that takes the outer scopes' exit before the completion, fail there.

A failure propagated out of the block, and a return in a function that starts
a call as a whole statement, run on the machine alone, as does the
conformance case `share-pos-exits-release-the-object`: the symbolic code has
no edge for a propagation, for such a start or for the joins of a return.
-/

namespace LeavingAtomic

open Kernel FirstCaseCorners

private abbrev σ1 := firstCaseStateSetting

/-! ## Programs left once by each kind of edge -/

/-- A program of the text `ls` whose `main` declares `cell` first, with the
handles its scope exits release, and the status it ends with. -/
private structure Trial where
  what : String
  text : String
  handles : List (String × String) := [("main", binderName "cell" [0])]
  status : Int

private def mainOf (body : List String) (before : List String := []) : String :=
  textOf (before ++ ["fn main() -> status: std::process::ExitStatus pure waits {",
    "  let cell = shared_new::<u8>(value: 3_u8);"] ++ body ++ ["}"])

private def sameLines : List String := ["fn same(x: u8) -> result: u8 pure {", "  return x;", "}", ""]

private def trials : List Trial := [
  { what := "a break", status := 0, text := FirstCaseProbe.leavingProgram "break" },
  { what := "a delivery", status := 0, text := FirstCaseProbe.leavingProgram "give" },
  { what := "a return", status := 0, text := FirstCaseProbe.leavingProgram "return" },
  { what := "a continue of a counted loop", status := 0, text := continueFromAtomic },
  { what := "a break under a conditional, past bindings of the block and the loop", status := 8,
    text := mainOf ["  let seen = 0_u8;", "  loop @out {", "    let step = 5_u8;", "    loop {", "      atomic value = &cell {",
      "        let old = value^;", "        if old == 3_u8 {", "          let sum = old +wrap step;",
      "          set value^ = sum;", "          break @out;", "        }", "      }", "    }", "  }",
      "  atomic value = &cell {", "    set seen = value^;", "  }", "  return std::process::exit_status(code: seen);"] },
  { what := "a continue of a loop, then a break", status := 2,
    text := mainOf ["  let turns = 0_u8;", "  loop {", "    atomic value = &cell {", "      if value^ == 3_u8 {",
      "        set value^ = 4_u8;", "        set turns = 1_u8;", "        continue;", "      }", "      set turns = turns +wrap 1_u8;",
      "      break;", "    }", "  }", "  return std::process::exit_status(code: turns);"] },
  { what := "a delivery of the state", status := 7,
    text := mainOf ["  let code = if 1_u8 == 1_u8 {", "    atomic value = &cell {", "      set value^ = 7_u8;", "      give value^;", "    }",
      "  } else {", "    give 1_u8;", "  }", "  return std::process::exit_status(code: code);"] },
  { what := "a delivery of a call's result", status := 6,
    text := mainOf (before := sameLines) ["  let code = if 1_u8 == 1_u8 {", "    atomic value = &cell {", "      let kept = 6_u8;",
      "      give same(x: kept);", "    }", "  } else {", "    give 1_u8;", "  }", "  return std::process::exit_status(code: code);"] },
  { what := "a return of the state under a conditional", status := 5,
    handles := [("keep", "cell"), ("main", binderName "cell" [0])],
    text := mainOf (before := ["fn keep(cell: Shared<u8>, want: u8) -> result: u8 pure waits {", "  atomic value = &cell {",
        "    let old = value^;", "    if old == want {", "      set value^ = 5_u8;", "      return value^;", "    }", "  }",
        "  return 1_u8;", "}", ""])
      ["  let handle = shared_share::<u8>(shared: &cell);", "  let code = keep(cell: move handle, want: 3_u8);",
       "  return std::process::exit_status(code: code);"] },
  { what := "a return of a call's result", status := 9,
    handles := [("keep", "cell"), ("main", binderName "cell" [0])],
    text := mainOf (before := sameLines ++ ["fn keep(cell: Shared<u8>) -> result: u8 pure waits {", "  atomic value = &cell {",
        "    let got = 9_u8;", "    return same(x: got);", "  }", "  return 1_u8;", "}", ""])
      ["  let handle = shared_share::<u8>(shared: &cell);", "  let code = keep(cell: move handle);",
       "  return std::process::exit_status(code: code);"] },
  { what := "a return with nothing to release", status := 4, handles := [("end_handle", "cell")],
    text := mainOf (before := ["fn end_handle(cell: Shared<u8>) -> result: unit pure {", "  return unit;", "}", ""])
      ["  atomic value = &cell {", "    end_handle(cell: move cell);", "    return std::process::exit_status(code: 4_u8);", "  }",
       "  return std::process::exit_status(code: 1_u8);"] }]

/-- What a run of a program is compared by: its source, its machine code and
its symbolic code. -/
private structure Coded where
  src : Source
  prm : Params
  code : SourceCodeK
  sym : SrcCode σ1

private def codedOf (text : String) (handles : List (String × String)) : Option Coded :=
  (sourceOf text).map fun src =>
    let prm := releasing handles
    { src, prm, code := { source := src, params := prm }, sym := srcCode prm (stateParamsOf prm src) src }

/-- The problems of every ready strand at each machine of an execution under
the symbolic code `sym`. -/
private def covers (c : Coded) (sym : SrcCode σ1) (ms : List (Machine SourcePt)) : List String :=
  match ms with
  | [] => ["no machine"]
  | m :: rest =>
    let F : FactsSpec σ1 :=
      { src := c.src, sym, derives := firstCaseDerives, hist := fun _ => (), referent := referentBinding }
    let last := rest.foldl (init := factsStart F m) fun k next =>
      let arrivals := stepArrivals k.prev next
      let results := arrivals.filterMap (DeclaredPlaces.returnedWitness c.code c.sym k)
      let wits := results ++ k.wits.filter fun w => (results.lookup w.1).isNone
      factsFrom F k.records wits k.problems arrivals next
    last.problems.map FirstCaseStates.problemText

/-- The points where the symbolic code stops short. -/
private def stopsShort (c : Coded) (sym : SrcCode σ1) : List SourcePt :=
  incompleteFlow c.prm c.src sym (Kernel.statesOf sym firstCaseDerives)

#eval expectNone "programs that leave an atomic block" <|
  trials.flatMap fun t =>
    match codedOf t.text t.handles with
    | none => [s!"{t.what}: the text derives no tree"]
    | some c =>
      let o := Kernel.run c.code {} 4000
      problem (endsWith (some o) t.status) s!"{t.what}: {shown (some o)}" ++
        ((covers c c.sym (picked c.code {} 4000 (Machine.start c.code))).take 2).map (s!"{t.what}: " ++ ·) ++
        problem (stopsShort c c.sym).isEmpty s!"{t.what}: no edge at {reprStr (stopsShort c c.sym)}"

/-! ## Where the object is released -/

/-- `main` leaves its atomic block by a `break` after two writes, while the
context it started waits for the object; the context gives back what it read
and writes 9. -/
private def waitedFor : String := mainOf
  (before := ["fn take(cell: Shared<u8>) -> result: u8 pure waits {", "  let seen = 0_u8;",
    "  atomic value = &cell when value^ != 3_u8 {", "    set seen = value^;", "    set value^ = 9_u8;", "  }", "  return seen;", "}", ""])
  ["  let handle = shared_share::<u8>(shared: &cell);", "  let r = spawn take(cell: move handle);", "  loop {",
   "    atomic value = &cell {", "      set value^ = 5_u8;", "      set value^ = 7_u8;", "      break;", "    }", "  }",
   "  return std::process::exit_status(code: r);"]

private def leaver (phase : Nat) : SourcePt := sp "main" [3, 0, 0, 0, 2] phase

private def rootAt (p : SourcePt) (m : Machine SourcePt) : Bool :=
  (m.strand? []).any fun st => (st.frames.head?.map (·.point)) == some p

private def holds (m : Machine SourcePt) (s : StrandId) : Bool :=
  (m.strand? s).any fun st => !st.holding.isEmpty

/-- The machines strand `s` steps through from `m`, until `stop` holds. -/
private def stepUntil (c : SourceCodeK) (s : StrandId) (stop : Machine SourcePt → Bool) :
    Nat → Machine SourcePt → List (Machine SourcePt)
  | 0, m => [m]
  | n + 1, m =>
    if stop m then [m]
    else
      match stepBy c {} m s with
      | some m' => m :: stepUntil c s stop n m'
      | none => [m]

/-- Go on with an execution from its last machine. -/
private def thenBy (ms : List (Machine SourcePt)) (more : Machine SourcePt → List (Machine SourcePt)) :
    List (Machine SourcePt) :=
  match ms.getLast? with
  | some m => ms.dropLast ++ more m
  | none => []

/-- The root context steps to the point just after the completion; the
started context then runs until it takes no step; the rest is `run`'s. -/
private def passedAtCompletion (c : SourceCodeK) : List (Machine SourcePt) :=
  thenBy (thenBy (stepUntil c [] (rootAt (leaver 13)) 100 (Machine.start c)) (stepUntil c [0] (fun _ => false) 100))
    (picked c {} 4000)

private def isAtomicEnd : Event → Bool
  | { kind := .atomicEnd _, .. } => true
  | _ => false

private def isAtomicEffect : Event → Bool
  | { kind := .atomicEffect _, .. } => true
  | _ => false

private def waited : Option Coded :=
  codedOf waitedFor [("take", "cell"), ("main", binderName "cell" [0])]

private def rootsAt (sym : SrcCode σ1) (p : SourcePt) : List String :=
  ((stateAt sym firstCaseDerives (SPt.of p)).map fun (st : State σ1) => st.roots.map (·.1)).getD []

/-- The root of the state `main`'s atomic statement holds. -/
private def stateRoot : String := referentName (binderName "value" [3, 0, 0, 0])

#eval expectNone "the object is released as the statement completes" <|
  match waited with
  | none => ["the text derives no tree"]
  | some c =>
    [picked c.code {} 4000 (Machine.start c.code), passedAtCompletion c.code].flatMap fun ms =>
      let trace := (ms.getLast?.map (·.trace.toList)).getD []
      let other := fun (m : Machine SourcePt) => m.strands.any fun st => st.id != [] && !st.holding.isEmpty
      problem ((ms.getLast?.bind (·.ended)).bind Fixture.statusOf == some 7) "the waiting context did not read 7" ++
        problem (ms.any (rootAt (leaver 12)) && ms.any (rootAt (leaver 13))) "the run passes no completion" ++
        problem (ms.all fun m => !rootAt (leaver 12) m || (holds m [] && !other m))
          "the object is not held up to the completion" ++
        problem (ms.all fun m => !rootAt (leaver 13) m || !holds m []) "the object is held after the completion" ++
        problem (eventsInOrder trace [fun e => e.strand == [] && isAtomicEnd e, fun e => e.strand == [0] && isAtomicEffect e])
          "the waiting statement does not take effect after the completion" ++
        problem (!eventsInOrder trace [fun e => e.strand == [0] && isAtomicEffect e, fun e => e.strand == [] && isAtomicEnd e])
          "the waiting statement takes effect before the completion" ++
        problem ((rootsAt c.sym (leaver 12)).contains stateRoot && !(rootsAt c.sym (leaver 13)).contains stateRoot)
          "the state root does not leave at the completion" ++
        covers c c.sym ms

/-! ## Controls -/

/-- The symbolic code without the end of the state root's scope at the
completion. -/
private def rootStays (sym : SrcCode σ1) : SrcCode σ1 :=
  FirstCaseStates.mapCode (·.filter fun
    | .leave r => r != stateRoot
    | _ => true) sym

/-- The acts a point's state takes on the edge from `p`. -/
private def actsFrom (sym : SrcCode σ1) (p : SourcePt) : Option (List (Act σ1)) :=
  sym.table.findSome? fun
    | (_, .step q acts) => if q == SPt.of p then some acts else none
    | _ => none

/-- The symbolic code that leaves the outer scopes on the edge the
completion belongs on, and completes on the next. -/
private def exitBeforeCompletion (sym : SrcCode σ1) : Option (SrcCode σ1) := do
  let completion ← actsFrom sym (leaver 12)
  let exit ← actsFrom sym (leaver 13)
  guard (!completion.isEmpty && !exit.isEmpty)
  return { sym with table := sym.table.map fun
    | (d, .step q acts) =>
      (d, .step q (if q == SPt.of (leaver 12) then exit else if q == SPt.of (leaver 13) then completion else acts))
    | other => other }

#eval expectNone "a state table that keeps the object's state past the completion is found" <|
  match waited with
  | none => ["the text derives no tree"]
  | some c =>
    let ms := passedAtCompletion c.code
    let found := fun (what : String) (sym : SrcCode σ1) =>
      let ps := covers c sym ms
      problem (ps.any fun p => p.startsWith s!"main at {(leaver 13).pos}, phase 13: the root {stateRoot} does not hold")
        s!"{what}: found {ps.take 2}"
    found "no scope end" (rootStays c.sym) ++
      match exitBeforeCompletion c.sym with
      | some sym => found "the exit before the completion" sym
      | none => ["the completion or the exit has no acts"]

private def returning : Option Coded :=
  (trials.find? (·.what == "a return")).bind fun t => codedOf t.text t.handles

/-- Without the edge from any of its points, a return out of an atomic block
is listed as stopping short there. -/
private def edgeMissing (phase : Nat) : List String :=
  match returning with
  | none => ["the text derives no tree"]
  | some c =>
    let p := sp "main" [1, 0, 1] phase
    let sym := { c.sym with arrivals := c.sym.arrivals.filter (·.1.1 != p) }
    problem (c.sym.arrivals.any (·.1.1 == p) && (stopsShort c sym).contains p) s!"phase {phase}: {reprStr (stopsShort c sym)}"

#eval expectNone "a return without an edge is listed" ([0, 12, 13].flatMap edgeMissing)

/-! ## On the machine alone -/

/-- The first case's parameters with the provisional resolution of the
prelude's variants and of a propagation's outcome. -/
private def withVariants (handles : List (String × String)) : Params :=
  { releasing handles with
    callee := fun src path =>
      match firstCaseParams.callee src path with
      | .unresolved _ => Fixture.callee src path
      | c => c
    outcome := Fixture.outcome }

/-- A failure leaves the block by `propagate`; a later statement on the same
object then takes effect and reads what the block wrote. -/
private def propagates : String := mainOf
  (before := ["fn tried(cell: Shared<u8>, given: Result<u8, unit>) -> result: Result<u8, unit> pure waits {",
    "  atomic value = &cell {", "    set value^ = 6_u8;", "    let inner = propagate given;", "    set value^ = inner;", "  }",
    "  return Ok<u8, unit>(value: 1_u8);", "}", ""])
  ["  let handle = shared_share::<u8>(shared: &cell);", "  let bad = Err<u8, unit>(error: unit);",
   "  let made = tried(cell: move handle, given: bad);", "  let seen = 0_u8;",
   "  atomic value = &cell {", "    set seen = value^;", "  }", "  let code = match made {", "    Ok(value: v) => {", "      give v;",
   "    }", "    Err(error: e) => {", "      give seen;", "    }", "  }", "  return std::process::exit_status(code: code);"]

#eval expectNone "a failure propagated out of an atomic block" <|
  let prm := withVariants [("tried", "cell"), ("main", binderName "cell" [0])]
  let o := runText propagates prm
  problem (endsWith o 6) (shown o)

/-- The case `share-pos-exits-release-the-object` of `tests/conformance`,
whose manifest gives the status 0. -/
private def exitsRelease : String := textOf [
  "fn early(cell: &Shared<u8>, want: u8) -> result: u8 reads(cell) waits {", "  atomic value = &cell^ {",
  "    if value^ == want {", "      return 1_u8;", "    }", "    set value^ = want;", "  }", "  return 2_u8;", "}", "",
  "fn looped(cell: &Shared<u8>) -> result: u8 reads(cell) waits {", "  let count = 0_u8;", "  loop @again {",
  "    atomic value = &cell^ {", "      set value^ = value^ +wrap 1_u8;", "      if value^ >= 5_u8 {", "        break @again;", "      }",
  "    }", "    set count = count +wrap 1_u8;", "  }", "  return count;", "}", "",
  "fn given(cell: &Shared<u8>, flag: Bool) -> result: u8 reads(cell) waits {", "  let picked = if flag {",
  "    atomic value = &cell^ {", "      give value^;", "    }", "  } else {", "    give 200_u8;", "  }", "  return picked;", "}", "",
  "fn tried(cell: &Shared<u8>, outcome: Result<u8, unit>) -> result: Result<u8, unit> reads(cell) waits {",
  "  atomic value = &cell^ {", "    let inner = propagate outcome;", "    set value^ = inner;", "  }",
  "  return Ok<u8, unit>(value: 3_u8);", "}", "",
  "fn main() -> status: std::process::ExitStatus pure waits {", "  let cell = shared_new::<u8>(value: 0_u8);",
  "  let first = early(cell: &cell, want: 0_u8);", "  atomic value = &cell {", "    set value^ = 0_u8;", "  }",
  "  let second = early(cell: &cell, want: 9_u8);", "  atomic value = &cell {", "    set value^ = 0_u8;", "  }",
  "  let iterations = looped(cell: &cell);", "  let yes = True();", "  let taken = given(cell: &cell, flag: yes);",
  "  let bad = Err<u8, unit>(error: unit);", "  let failed = tried(cell: &cell, outcome: bad);",
  "  let good = Ok<u8, unit>(value: 6_u8);", "  let passed = tried(cell: &cell, outcome: good);", "  let final_value = 0_u8;",
  "  atomic value = &cell {", "    set final_value = value^;", "  }",
  "  if first != 1_u8 {", "    return std::process::exit_status(code: 11_u8);", "  }",
  "  if second != 2_u8 {", "    return std::process::exit_status(code: 12_u8);", "  }",
  "  if iterations != 4_u8 {", "    return std::process::exit_status(code: 13_u8);", "  }",
  "  if taken != 5_u8 {", "    return std::process::exit_status(code: 14_u8);", "  }",
  "  if final_value != 6_u8 {", "    return std::process::exit_status(code: 15_u8);", "  }",
  "  return std::process::exit_status(code: 0_u8);", "}"]

#eval expectNone "share-pos-exits-release-the-object" <|
  let o := runText exitsRelease (withVariants [("main", binderName "cell" [0])])
  problem (endsWith o 0) (shown o)

/-- A return out of an atomic block in a function that started a call as a
whole statement. -/
private def returnsAfterStart : String := mainOf
  (before := ["fn put(cell: Shared<u8>) -> result: unit pure waits {", "  atomic value = &cell {", "    set value^ = 8_u8;", "  }",
    "  return unit;", "}", ""])
  ["  let handle = shared_share::<u8>(shared: &cell);", "  spawn put(cell: move handle);", "  atomic value = &cell {",
   "    let code = 2_u8;", "    return std::process::exit_status(code: code);", "  }",
   "  return std::process::exit_status(code: 1_u8);"]

-- The return completes the statement and ends its binding, then joins once
-- and releases the handle once.
#eval expectNone "a return that joins after an atomic block" <|
  let prm := releasing [("put", "cell"), ("main", binderName "cell" [0])]
  let o := runText returnsAfterStart prm
  let root := (traceOf o).filter (·.strand == [])
  let ends := fun (x : String) (e : Event) => match e.kind with
    | .scopeEnd rs => rs.any fun
      | .binding _ y => y == x
      | _ => false
    | _ => false
  let consumes := fun (e : Event) => match e.kind with
    | .access { kind := .consume, place := { root := .binding _ x, path := [] }, .. } => x == binderName "cell" [0]
    | _ => false
  let points := rootArrivals returnsAfterStart prm
  let at_ := fun (phase : Nat) => sp "main" [3, 0, 1] phase
  problem (endsWith o 2) (shown o) ++
    problem (inOrder points [at_ 0, at_ 12, at_ 13, at_ 14, at_ 9, at_ 4]) s!"main arrives at {reprStr points}" ++
    problem (eventsInOrder root [ends (binderName "code" [3, 0, 0]), isAtomicEnd, ends (binderName "value" [3, 0]),
      rootEvent (.join [0]), consumes]) "the exits, the join and the release are not in order" ++
    problem ((root.filter (rootEvent (.join [0]))).length == 1 && (root.filter consumes).length == 1)
      "the return does not join once and release once"

/-- The same function with the start after the statement: the return reaches
its joins, for which the symbolic code has no edge. -/
private def returnsBeforeStart : Option Coded :=
  codedOf (mainOf (before := ["fn idle() -> result: unit pure waits {", "  return unit;", "}", ""])
    ["  atomic value = &cell {", "    return std::process::exit_status(code: 0_u8);", "  }", "  spawn idle();",
     "  return std::process::exit_status(code: 1_u8);"]) [("main", binderName "cell" [0])]

#guard returnsBeforeStart.any fun c => stopsShort c c.sym == [sp "main" [1, 0, 0] 14]

end LeavingAtomic
