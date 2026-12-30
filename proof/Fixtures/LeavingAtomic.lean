import Whitefoot.MachineKey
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
specification, and the symbolic code covers every machine of the run, under the
first case's typing. A failure propagated out of the block, a call's or a
binding's, runs under the fragment's typing, which has the enum it takes
apart. Where the function starts a call as a whole statement, the return joins
it after the completion.

Two executions of one program have a context that waits for the object. In
the second the root context stands just after the completion while the
context changes the state. The state table must then no longer have the
object's state: two controls that keep it, one without the scope end and one
that takes the outer scopes' exit before the completion, fail there.

The conformance case `share-pos-exits-release-the-object` runs on the machine
alone: neither typing has the prelude's generic `Result` it declares.
-/

namespace LeavingAtomic

open Kernel FirstCaseCorners

abbrev σ1 := firstCaseStateSetting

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

/-- A return out of an atomic block in a function whose later statement
starts a call as a whole statement: it joins, with nothing started. -/
private def returnBeforeStart : String := mainOf (before := ["fn idle() -> result: unit pure waits {", "  return unit;", "}", ""])
  ["  atomic value = &cell {", "    return std::process::exit_status(code: 3_u8);", "  }", "  spawn idle();",
   "  return std::process::exit_status(code: 1_u8);"]

/-- A return out of an atomic block in a function that started a call as a
whole statement. -/
private def returnAfterStart : String := mainOf
  (before := ["fn put(cell: Shared<u8>) -> result: unit pure waits {", "  atomic value = &cell {", "    set value^ = 8_u8;", "  }",
    "  return unit;", "}", ""])
  ["  let handle = shared_share::<u8>(shared: &cell);", "  spawn put(cell: move handle);", "  atomic value = &cell {",
   "    let code = 2_u8;", "    return std::process::exit_status(code: code);", "  }",
   "  return std::process::exit_status(code: 1_u8);"]

private def startHandles : List (String × String) := [("put", "cell"), ("main", binderName "cell" [0])]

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
       "  return std::process::exit_status(code: 1_u8);"] },
  { what := "a return before a start", status := 3, text := returnBeforeStart },
  { what := "a return after a start", status := 2, text := returnAfterStart, handles := startHandles }]

/-- What a run of a program is compared by: its source, its machine code and
its symbolic code. -/
structure Coded where
  src : Source
  prm : RowParams
  code : SourceCodeK
  sym : SrcCode σ1

def codedOf (text : String) (handles : List (String × String)) : Option Coded :=
  (sourceOf text).map fun src =>
    let prm := releasing handles
    { src, prm, code := { source := src, params := prm }, sym := srcCode prm (stateParamsOf prm src) src }

/-- The problems of every ready strand at each machine of an execution under
the symbolic code `sym`. -/
def covers (c : Coded) (sym : SrcCode σ1) (ms : List (Machine SourcePt)) : List String :=
  match ms with
  | [] => ["no machine"]
  | m :: rest =>
    let F : FactsSpec σ1 :=
      { src := c.src, sym, derives := firstCaseDerives, hist := ValidityDigest.ofTrace, referent := referentBinding }
    let last := rest.foldl (init := factsStart F m) fun k next =>
      let arrivals := stepArrivals k.prev next
      let results := arrivals.filterMap (DeclaredPlaces.returnedWitness c.code c.sym k)
      let wits := results ++ k.wits.filter fun w => (results.lookup w.1).isNone
      factsFrom F k.records wits k.problems arrivals next
    last.problems.map FirstCaseStates.problemText

/-- The points where the symbolic code stops short. -/
def stopsShort (c : Coded) (sym : SrcCode σ1) : List SourcePt :=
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

def rootAt (p : SourcePt) (m : Machine SourcePt) : Bool :=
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
  | { kind := .atomicEffect _ _, .. } => true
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
      problem ((ms.getLast?.bind (·.ended)).bind Fixture.resultStatus == some 7) "the waiting context did not read 7" ++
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

/-- Without the edge from any of its points, a return out of an atomic block
is listed as stopping short there. -/
private def edgeMissing (what : String) (pos : SPos) (phase : Nat) : List String :=
  match (trials.find? (·.what == what)).bind fun t => codedOf t.text t.handles with
  | none => [s!"{what}: no program, or its text derives no tree"]
  | some c =>
    let p := sp "main" pos phase
    let sym := { c.sym with arrivals := c.sym.arrivals.filter (·.1.1 != p) }
    problem (c.sym.arrivals.any (·.1.1 == p) && (stopsShort c sym).contains p)
      s!"{what}, phase {phase}: {reprStr (stopsShort c sym)}"

#eval expectNone "a return without an edge is listed" <|
  [0, 12, 13, 9].flatMap (edgeMissing "a return" [1, 0, 1]) ++
    [0, 12, 13, 14, 9].flatMap (edgeMissing "a return before a start" [1, 0, 0])

/-- The first case's parameters with the provisional resolution of the
prelude's variants and of a propagation's outcome. -/
def withVariants (handles : List (String × String)) : RowParams :=
  { releasing handles with
    callee := fun src path =>
      match firstCaseParams.callee src path with
      | .unresolved _ => Fixture.callee src path
      | c => c
    arm := Fixture.params.arm
    outcome := Fixture.outcome }

/-! ## A failure propagated out of the block [ERR-3] -/

/-- A run of `tried`, which writes 6 to the object, propagates the outcome
`checked` gives for `n`, of the call itself or of a binding, and writes the
payload; `main` then reads the object and tells a failure by 9. The run ends
with 0 where the two are `seen` and `code`. -/
private structure Tried where
  n : Nat
  seen : Nat
  code : Nat
  ofCall : Bool
  starts : Bool
  outside : Bool := false

private def Tried.what (t : Tried) : String :=
  s!"a propagated {if t.ofCall then "call" else "binding"} from {t.n}{if t.starts then ", after a start" else ""}"

private def Tried.text (t : Tried) : String := DeclaredPlaces.sumDecl ++ textOf (
  ["fn checked(n: u64) -> made: Sum pure {", "  if n == 0_u64 {", "    let o = Overflow();", "    return Err(error: o);", "  }",
    "  return Ok(value: n);", "}", "", "fn idle() -> result: unit pure waits {", "  return unit;", "}", "",
    "fn tried(cell: Shared<u64>, n: u64) -> made: Sum pure waits {", "  let given = checked(n: n);"] ++
  (if t.starts then ["  spawn idle();"] else []) ++
  (let enter := ["  atomic value = &cell {", "    set value^ = 6_u64;"]
   let bind := [s!"  let inner = propagate {if t.ofCall then "checked(n: n)" else "given"};"]
   if t.outside then bind ++ enter else enter ++ bind) ++
  ["    set value^ = inner;", "  }",
    "  return Ok(value: 1_u64);", "}", "",
    "fn main() -> status: std::process::ExitStatus pure waits {", "  let cell = shared_new::<u64>(value: 3_u64);",
    "  let handle = shared_share::<u64>(shared: &cell);", s!"  let made = tried(cell: move handle, n: {t.n}_u64);",
    "  let seen = 0_u64;", "  atomic value = &cell {", "    set seen = value^;", "  }", "  let code = match made {",
    "    Ok(value: v) => {", "      give v;", "    }", "    Err(error: e) => {", "      give 9_u64;", "    }", "  }",
    s!"  if seen == {t.seen}_u64 \{", s!"    if code == {t.code}_u64 \{", "      return std::process::exit_status(code: 0_u8);",
    "    }", "  }", "  return std::process::exit_status(code: 1_u8);", "}"])

private def tried : List Tried :=
  [(false, false), (false, true), (true, false), (true, true)].flatMap fun (ofCall, starts) =>
    [{ n := 0, seen := 6, code := 9, ofCall, starts }, { n := 4, seen := 4, code := 1, ofCall, starts }]

private def triedParams : RowParams := withVariants [("tried", "cell"), ("main", binderName "cell" [0])]

/-- What fails of STATE-1 along a program's run, and of its symbolic code
beside it, where the edges from the point `without`, if any, are gone. -/
private def Tried.problems (t : Tried) (without : Option SourcePt := none) : List String × List String :=
  match DeclaredPlaces.treeOf t.text with
  | none => (["the text derives no tree"], [])
  | some tree =>
    let src := readSource tree
    let c := DeclaredPlaces.symOf tree none triedParams
    let c := { c with arrivals := c.arrivals.filter fun a => some a.1.1 != without }
    (DeclaredPlaces.runProblemsOf { source := src, params := triedParams }
        ({ src, sym := c, derives := Fixture.srcDerives, hist := fun _ => (), referent := referentBinding } :
          FactsSpec (Fixture.sourceStateSettingOf (Fixture.typeDeclsOf tree))),
      DeclaredPlaces.codeProblems triedParams src c Fixture.srcDerives)

#eval expectNone "a failure propagated out of an atomic block" <|
  tried.flatMap fun t =>
    let (run, code) := t.problems
    (run.take 2 ++ code).map (s!"{t.what}: " ++ ·)

/-- Follow the failing propagation with and without a whole join. -/
private def savedFailureInterval (t : Tried) : Option (List String) := do
  let starts := t.starts
  let tree ← DeclaredPlaces.treeOf t.text
  let c : SourceCodeK := { source := readSource tree, params := triedParams }
  let pos : SPos := [if starts then 2 else 1] ++ (if t.outside then [] else [0, 1])
  let savedPoint := sp "tried" pos (if t.outside then 14 else 12)
  let throughSave := stepUntil c [] (rootAt savedPoint) 100 (Machine.start c)
  let before ← throughSave.dropLast.getLast?
  let saved ← throughSave.getLast?
  let st ← saved.strand? []
  let fr ← st.frames.head?
  let [dest] := fr.dests | none
  let q := st.reached (Place.binding fr.act (hiddenName "ret0" pos))
  let operandName := if t.ofCall then hiddenName "result" pos else binderName "given" [0]
  let operand := st.reached (Place.binding fr.act operandName)
  let failure ← before.store.get? operand
  let joining := fun (m : Machine SourcePt) => (m.strand? []).any fun s =>
    match s.mode with
    | .joining ids _ next => ids == [[0]] && next == sp "tried" pos 9
    | _ => false
  let (afterSave, waitProblems) ← if starts then do
    let throughJoin := stepUntil c [] joining 100 saved
    let waiting ← throughJoin.getLast?
    let childSteps := stepUntil c [0] (fun _ => false) 100 waiting
    let completed ← childSteps.getLast?
    let afterSave := thenBy (thenBy throughJoin (fun _ => childSteps)) (picked c {} 100)
    pure (afterSave, problem (joining waiting && childSteps.length > 1 && (completed.strand? [0]).any (·.completed))
      "the child did not run to completion while the parent waited")
  else
    let afterSave := picked c {} 100 saved
    let at_ := fun phase m => rootAt (sp "tried" pos phase) m
    pure (afterSave, problem ((afterSave.zip afterSave.tail).any (fun (m, n) => at_ 13 m && at_ 9 n))
      "the atomic exit did not go straight from phase 13 to phase 9" ++
      problem (afterSave.all (!at_ 14 ·)) "the run entered phase 14 without a start")
  let touches := fun (e : Event) => match e.kind with
    | .access a => a.place.overlaps q
    | _ => false
  let pairs := afterSave.zip afterSave.tail
  let interval := pairs.takeWhile fun (before, _) =>
    !rootAt (sp "tried" pos 4) before || (before.strand? []).any (fun s => !s.pending.isEmpty)
  let (sink, returned) ← pairs[interval.length]?
  let atRelease := st.reached (Place.binding fr.act "cell")
  let release := fun (e : Event) => match e.kind with
    | .access a => e.strand == [] && a.kind == .consume && a.place == atRelease
    | _ => false
  let intervening := interval.flatMap fun (m, n) => stepEvents m n
  let final ← afterSave.getLast?
  pure <| problem (rootAt savedPoint saved && saved.store.get? q == some failure &&
      (stepEvents before saved).any touches) "the forwarding step did not save the original failure" ++
    waitProblems ++
    problem (if starts then eventsInOrder intervening [rootEvent (.join [0]), release]
      else intervening.any release && intervening.all (fun e => !rootEvent (.join [0]) e))
      "the join or release events differ from the expected path" ++
    problem (intervening.all (!touches ·) && interval.all (fun (m, n) =>
      m.store.acts.contains fr.act && n.store.acts.contains fr.act)) "the interval touched the result or ended its activation" ++
    problem (sink.store.get? q == some failure && (stepEvents sink returned).any touches &&
      returned.store.get? (st.reached dest) == some failure && final.ended.bind Fixture.resultStatus == some 0)
      "the sink did not take the saved failure and deliver it to the caller"

#eval expectNone "a saved failure is untouched while its child runs and its releases finish" <|
  (savedFailureInterval { n := 0, seen := 6, code := 9, ofCall := false, starts := true }).getD
    ["the execution did not reach the return sink"]

#eval expectNone "a saved failure leaves atomic directly for phase 9 without a start" <|
  (savedFailureInterval { n := 0, seen := 6, code := 9, ofCall := false, starts := false }).getD
    ["the execution did not reach the return sink"]

-- Without its edge from any of its points, a propagated failure is found by
-- the run's comparison and by the check of the code.
#eval expectNone "a propagated failure without an edge is found" <|
  match tried.find? fun t => t.n == 0 && t.ofCall && t.starts with
  | none => ["no such program"]
  | some t => [1, 12, 13, 14, 9].flatMap fun phase =>
      let (run, code) := t.problems (some (sp "tried" [2, 0, 1] phase))
      problem (!run.isEmpty) s!"phase {phase}: the run finds nothing" ++
        problem (code.any (·.startsWith s!"tried at {([2, 0, 1] : SPos)}, phase {phase}: ")) s!"phase {phase}: {code}"

/-! ## The same wait outside an atomic statement [WAIT-3] -/

/-- Both orders reach the standalone join with the result already stored. -/
private def ordinary := mainOf (before := ["fn idle() -> result: unit pure waits {", "  return unit;", "}", ""])
  ["  spawn idle();", "  return std::process::exit_status(code: 7_u8);"]

#eval expectNone "a return before or after the child finishes" <|
  match codedOf ordinary [("main", binderName "cell" [0])] with
  | none => ["no program"]
  | some c =>
    let p := fun phase => sp "main" [2] phase
    let points := rootArrivals ordinary c.prm
    let orders : List Bool := match closureOf c.code ({} : Env).unordered (fun _ => true) id Machine.sameKeyB 200 with
      | .closed ms => ms.filterMap fun (m : Machine SourcePt) => do
        let s ← m.strand? []
        let .run := s.mode | none
        guard ((← s.frames.head?).point == p 14)
        return (← m.strand? [0]).completed
      | _ => []
    problem (orders.contains true && orders.contains false) s!"completion at join: {orders}" ++
      problem (inOrder points ([0, 14, 9, 4].map p)) s!"main arrives at {reprStr points}" ++
      problem (endsWith (runText ordinary c.prm) 7) "lost return value" ++
      covers c c.sym (picked c.code {} 4000 (Machine.start c.code)) ++
      [(0, 14), (14, 9), (9, 4)].flatMap fun (phase, dest) =>
        problem (c.sym.arrivals.any fun a => a.1 == (p phase, p dest))
          s!"missing return edge at {phase}"

/-- Move the propagation before the block. Failure skips every write in it. -/
private def outsideFailure : Tried := { n := 0, seen := 3, code := 9, ofCall := true, starts := true, outside := true }

#eval expectNone "a resumed propagation saves before the standalone join and returns the original failure" <|
  (savedFailureInterval outsideFailure).getD ["the execution did not reach the return sink"]

#eval expectNone "a failed propagation joins before releasing cell" <|
  let (run, code) := outsideFailure.problems
  let result := runText outsideFailure.text triedParams
  problem (endsWith result 0) (shown result) ++ run.take 2 ++ code ++ [1, 14, 9].flatMap fun phase =>
    let p := sp "tried" [2] phase
    let (missing, gaps) := outsideFailure.problems (some p)
    problem (!missing.isEmpty && gaps.any (·.startsWith s!"tried at {p.pos}, phase {phase}: "))
      s!"missing edge undetected at {phase}"

/-! ## On the machine alone -/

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

/-! ## The order of a return's exits, its join and its release -/

-- The return completes the statement and ends its binding, then joins once
-- and releases the handle once.
#eval expectNone "a return that joins after an atomic block" <|
  let prm := releasing startHandles
  let o := runText returnAfterStart prm
  let root := (traceOf o).filter (·.strand == [])
  let ends := fun (x : String) (e : Event) => match e.kind with
    | .scopeEnd rs => rs.any fun
      | .binding _ y => y == x
      | _ => false
    | _ => false
  let consumes := fun (e : Event) => match e.kind with
    | .access { kind := .consume, place := { root := .binding _ x, path := [] }, .. } => x == binderName "cell" [0]
    | _ => false
  let points := rootArrivals returnAfterStart prm
  let at_ := fun (phase : Nat) => sp "main" [3, 0, 1] phase
  problem (endsWith o 2) (shown o) ++
    problem (inOrder points [at_ 0, at_ 12, at_ 13, at_ 14, at_ 9, at_ 4]) s!"main arrives at {reprStr points}" ++
    problem (eventsInOrder root [ends (binderName "code" [3, 0, 0]), isAtomicEnd, ends (binderName "value" [3, 0]),
      rootEvent (.join [0]), consumes]) "the exits, the join and the release are not in order" ++
    problem ((root.filter (rootEvent (.join [0]))).length == 1 && (root.filter consumes).length == 1)
      "the return does not join once and release once"

/-- [WAIT-3, STOR-3] Either child can finish first. The other must still
hold up the return with both scopes intact, even if it started outside
the branch that returns. -/
private def nestedStarts := mainOf
  (before := ["fn idle() -> result: unit pure waits {", "  return unit;", "}", ""])
  ["  spawn idle();", "  if 1_u8 == 1_u8 {",
   "    let inner = shared_share::<u8>(shared: &cell);", "    spawn idle();",
   "    return std::process::exit_status(code: 7_u8);", "  }",
   "  return std::process::exit_status(code: 1_u8);"]

#eval expectNone "both starts join before either scope releases its handle" <|
  let outer := binderName "cell" [0]
  let inner := binderName "inner" [2, 0, 0]
  let ret := sp "main" [2, 0, 2] 14
  let roots := [hiddenName "ret0" ret.pos, inner, outer].map fun x => (Place.binding ([], 0) x).root
  match codedOf nestedStarts [("main", outer), ("main", inner)] with
  | none => ["no program"]
  | some c =>
    [([0], [1]), ([1], [0])].flatMap fun (first, last) =>
      let advance := fun s => stepUntil c.code s (fun _ => false) 100
      let saved := stepUntil c.code [] (rootAt ret) 100 (Machine.start c.code)
      let waiting := thenBy (thenBy saved (advance first)) (advance [])
      let ms := thenBy (thenBy waiting (advance last)) (advance [])
      let consume := fun x => rootEvent (.access { kind := .consume, place := Place.binding ([], 0) x })
      let problems :=
        problem (saved.getLast?.any (rootAt ret)) "no separate join after saving the result" ++
        problem (waiting.getLast?.any fun m =>
          (m.strand? first).any (·.completed) && (m.strand? last).any (!·.completed) &&
          roots.all (fun r => (m.store.root? r).isSome) &&
          (stepBy c.code {} m []).isNone) "one child left but the result or a handle is missing, or main can step" ++
        problem (ms.getLast?.any fun m => m.ended.bind Fixture.resultStatus == some 7 &&
          let events := m.trace.toList
          let order := [rootEvent (.join [0]), rootEvent (.join [1]), consume inner, consume outer,
            rootEvent (.endOfLife ([], 0) false)]
          eventsInOrder events order && order.all (fun p => (events.filter p).length == 1))
          "wrong status, joins or handle lifetime" ++
        (covers c c.sym ms).take 2
      problems.map (s!"first child {reprStr first}: " ++ ·)

end LeavingAtomic
