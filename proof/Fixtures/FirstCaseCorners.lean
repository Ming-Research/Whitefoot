import Whitefoot.OverlapCase
import Fixtures.SourceStates
import Whitefoot.FirstCase

/-!
# Corners of the derived starts, joins, atomic statements and views

`Fixtures/FirstCase.lean` checks the rows and views `Whitefoot/Rows.lean` and
`Whitefoot/SourceViews.lean` derive on the first concurrent case and a few
programs written for them. These checks run the same derivation on other
source forms and compare it with what the specification states:

- where [WAIT-3] puts the join of a binding statement's starting call when a
  later statement of its block holds a `break`, `continue`, delivery or
  label that stays inside that block, and when it holds one that leaves it,
  or names the binding only in a nested block or a condition;
- two joins at one block's end reached from a conditional's arm, a join
  named by a later starting call's argument, and a join at the end of an
  ordinary loop's body on each pass;
- a join between two adjacent calls when the second call first names the
  started call's result, with and without automatic overlap enabled;
- the joins of starting calls written as whole statements at the return of
  their activation, on the conformance cases
  `wait3-pos-join-at-activation-exit` and `share-pos-guard-waits-for-starter`,
  run from their source with the exit status their manifest entries give;
- an atomic statement whose block holds a loop left by `break`, a
  conditional, or a delivery to an initializer inside the block, which
  complete at the block's end [SHARE-3], and one left by `continue`, which
  the rows report as outside the model;
- the views of chapter 12 on conformance cases of WAIT-3 and SHARE-2 and on
  minimal programs, against the verdict the manifest gives, and the rule it
  names where it is one of the three the views judge.

Each check lists every case that disagrees and fails the module's build
with them.
-/

namespace FirstCaseCorners

open Kernel

/-- A program's text from its lines, each followed by its LF. -/
def textOf (ls : List String) : String := String.join (ls.map (· ++ "\n"))

/-- The derivation tree of a program's text. -/
def treeOf (text : String) : Option Tree :=
  match judgeRecord .source (bytesOf text) with
  | .derived t _ => some t
  | _ => none

/-- The derivation tree of a program's text, read as a source. -/
def sourceOf (text : String) : Option Source := (treeOf text).map readSource

/-- A point of a function. -/
def sp (fn : String) (pos : List Nat) (phase : Nat := 0) : SourcePt := { fn, pos, phase }

/-- The machines an execution passes through as `run` picks its steps, from
`m`, at most `fuel` steps. -/
def picked {C P : Type} [Code C P] (c : C) (env : Env) : Nat → Machine P → List (Machine P)
  | 0, m => [m]
  | n + 1, m =>
    match m.ended with
    | some _ => [m]
    | none =>
      match pick c env m with
      | some m' => m :: picked c env n m'
      | none => [m]

/-- Whether `want` occurs in `xs` in order. -/
def inOrder (xs want : List SourcePt) : Bool :=
  match want with
  | [] => true
  | w :: ws =>
    match xs.dropWhile (· != w) with
    | _ :: rest => inOrder rest ws
    | [] => false

/-- The first case's parameters, with releases at the scope ends of the
handle bindings `handles` names, each a function and a binding: the stand-in
for part L4's releases [STOR-3] that `firstCaseParams` gives the first case,
for another program's handles of a `Shared` object. What else the first case's
parameters say of its bindings, that each is live and holds a `u64`, they do
not say here: an assignment overwrites, and a result of a type the first case
has not is consumed. -/
def releasing (handles : List (String × String)) : RowParams :=
  { firstCaseParams with
    displaced := fun _ _ _ => some .vacant
    copyResult := Fixture.copyResult
    release := fun pt act gone =>
      (gone.filter fun b => handles.contains (pt.fn, b)).map fun b => (Place.binding act b, firstCaseWalk) }

/-- The code of a program's text under parameters. -/
def codeFor (text : String) (prm : RowParams) : Option SourceCodeK :=
  (sourceOf text).map fun src => { source := src, params := prm }

/-- How the interpreter's run of a program's text ends. -/
def runText (text : String) (prm : RowParams) : Option (Outcome SourcePt) :=
  (codeFor text prm).map fun c => Kernel.run c {} 4000

/-- The points the root context arrives at in the interpreter's run of a
program's text, in order. -/
def rootArrivals (text : String) (prm : RowParams) : List SourcePt :=
  match codeFor text prm with
  | some c =>
    ((arrivalSteps (picked c {} 4000 (Machine.start c))).filter (·.1.strand == [])).map (·.1.frame.point)
  | none => []

/-- A run's end, as text for a failing check. -/
def shown : Option (Outcome SourcePt) → String
  | some (.ended h _) => s!"ended with status {reprStr (Fixture.resultStatus h)}"
  | some (.stopped stops _) => s!"stopped with {reprStr stops}"
  | some (.outOfFuel _) => "out of fuel"
  | none => "the text derives no tree"

/-- Whether a run ended with status `n`. -/
def endsWith (o : Option (Outcome SourcePt)) (n : Int) : Bool :=
  match o with
  | some (.ended h _) => Fixture.resultStatus h == some n
  | _ => false

/-- The trace of a run that ended. -/
def traceOf (o : Option (Outcome SourcePt)) : List Event :=
  match o with
  | some (.ended _ m) => m.trace.toList
  | _ => []

/-- Whether a run stopped with the root context waiting to join strand `s`. -/
def rootWaitsToJoin (o : Option (Outcome SourcePt)) (s : StrandId) : Bool :=
  match o with
  | some (.stopped stops _) => stops.contains ([], .waits (.join s))
  | _ => false

/-- Fails the module's build with `what` and each problem, unless there is
none. -/
def expectNone (what : String) (problems : List String) : IO Unit :=
  if problems.isEmpty then pure () else throw (IO.userError s!"{what}: {problems}")

/-- The problem a check names when `ok` fails. -/
def problem (ok : Bool) (what : String) : List String := if ok then [] else [what]

/-! ## Where a binding statement's starting call joins [WAIT-3]

A started context waits at its guard until the root context's atomic
statement sets the state; the binding `r` is first named after that
statement. Between the starting call and the atomic statement stands one
statement, `middle`. When `middle` neither names `r` nor holds an edge that
leaves the counted loop's body, the join comes after the atomic statement,
and the run ends with the started call's 3. When it does either, the join
comes before `middle`, and the root context waits there for a context that
waits for it: the run stops. -/

/-- The started call: it waits until the state is set, then returns 3. -/
def waitSetLines : List String := [
  "fn wait_set(cell: Shared<u64>) -> result: u8 pure waits {",
  "  atomic value = &cell when value^ != 0_u64 {",
  "    set value^ = 2_u64;",
  "  }",
  "  return 3_u8;",
  "}",
  ""]

/-- The program with `middle` as the statement at `main [2, 0, 2]`. -/
def middleProgram (middle : List String) : String := textOf (waitSetLines ++ [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u64>(value: 0_u64);",
  "  let seen = 0_u8;",
  "  for @once (index in 0_u64..1_u64) {",
  "    let handle = shared_share::<u64>(shared: &cell);",
  "    let r = spawn wait_set(cell: move handle);"] ++ middle.map ("    " ++ ·) ++ [
  "    atomic value = &cell {",
  "      set value^ = 1_u64;",
  "    }",
  "    set seen = r;",
  "  }",
  "  return std::process::exit_status(code: seen);",
  "}"])

/-- The releases of the middle programs: the started call's parameter and
`main`'s `cell`. -/
def middleParams : RowParams := releasing [("wait_set", "cell"), ("main", binderName "cell" [0])]

/-- Middle statements that neither name `r` nor leave the loop's body: their
`break`, `continue`, labelled `break` and delivery each go to a target
inside it [GRAM-13, GIVE-1]. -/
def staysInBlock : List (String × List String) := [
  ("a break of a loop inside the block", ["loop {", "  break;", "}"]),
  ("a continue of a counted loop inside the block", ["for @inner (turn in 0_u64..1_u64) {", "  continue;", "}"]),
  ("a break labelled with a loop inside the block", ["loop @inner {", "  loop {", "    break @inner;", "  }", "}"]),
  ("a delivery to the middle statement's own initializer",
    ["let k = if 1_u8 == 1_u8 {", "  give 1_u8;", "} else {", "  give 0_u8;", "}"])]

/-- Middle statements that leave the loop's body or name `r`, though only in
a branch not taken: the join comes at their beginning [WAIT-3]. -/
def leavesOrNames : List (String × List String) := [
  ("a break of the counted loop around the block", ["if 1_u8 == 0_u8 {", "  break;", "}"]),
  ("a continue of the counted loop around the block", ["if 1_u8 == 0_u8 {", "  continue;", "}"]),
  ("a break of an inner loop labelled with the counted loop's label", ["loop {", "  break @once;", "}"]),
  ("a return in a branch", ["if 1_u8 == 0_u8 {", "  return std::process::exit_status(code: 9_u8);", "}"]),
  ("a name of r in a nested block", ["if 1_u8 == 0_u8 {", "  set seen = r;", "}"]),
  ("a name of r in an initializer's condition",
    ["let k = if r == 0_u8 {", "  give 1_u8;", "} else {", "  give 0_u8;", "}"])]

-- Kept inside the block, the join comes after the atomic statement, before
-- the statement that names `r`, and the run ends with 3.
#eval expectNone "a middle statement that stays in the block moves the join" <|
  staysInBlock.flatMap fun (what, middle) =>
    let text := middleProgram middle
    let o := runText text middleParams
    problem (endsWith o 3) s!"{what}: {shown o}" ++
      problem (inOrder (rootArrivals text middleParams) [sp "main" [2, 0, 3], sp "main" [2, 0, 1] 5, sp "main" [2, 0, 4]])
        s!"{what}: the root context arrives at {reprStr (rootArrivals text middleParams)}"

-- Leaving the block or naming `r`, the join comes before the middle
-- statement, and the root context waits there for the started context.
#eval expectNone "a middle statement that leaves the block or names r does not join first" <|
  leavesOrNames.flatMap fun (what, middle) =>
    let o := runText (middleProgram middle) middleParams
    problem (rootWaitsToJoin o [0]) s!"{what}: {shown o}"

/-! ## Joins at one site, of a named argument, and on each pass of a loop -/

/-- A call that gives back its argument. -/
def giveBackLines : List String := [
  "fn give_back(x: u8) -> result: u8 pure waits {",
  "  return x;",
  "}",
  ""]

/-- Two starting calls bound in a conditional's arm whose later statement
names neither: both join at the arm's end, in order, before the statement
after the conditional. -/
def joinsAtArmEnd : String := textOf (giveBackLines ++ [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let total = 0_u8;",
  "  if 1_u8 == 1_u8 {",
  "    let a = spawn give_back(x: 1_u8);",
  "    let b = spawn give_back(x: 2_u8);",
  "    set total = 7_u8;",
  "  }",
  "  return std::process::exit_status(code: total);",
  "}"])

/-- A starting call whose argument names the binding of an earlier one: the
earlier joins before the later starts. -/
def joinsForAnArgument : String := textOf (giveBackLines ++ [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let a = spawn give_back(x: 1_u8);",
  "  let b = spawn give_back(x: a);",
  "  return std::process::exit_status(code: b);",
  "}"])

/-- A starting call bound in an ordinary loop's body, joined at the body's
end on each pass; the third pass breaks before it starts another. -/
def joinsEachPass : String := textOf (giveBackLines ++ [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let n = 0_u8;",
  "  loop {",
  "    if n == 2_u8 {",
  "      break;",
  "    }",
  "    let a = spawn give_back(x: 1_u8);",
  "    set n = n +wrap 1_u8;",
  "  }",
  "  return std::process::exit_status(code: n);",
  "}"])

/-- Whether an event is strand `[]`'s of kind `k`. -/
def rootEvent (k : EvKind) (e : Event) : Bool := e.strand == [] && e.kind == k

#eval expectNone "joins at a site, for an argument and on each pass" <|
  let atEnd := runText joinsAtArmEnd (releasing [])
  let arm := rootArrivals joinsAtArmEnd (releasing [])
  let forArg := runText joinsForAnArgument (releasing [])
  let passes := runText joinsEachPass (releasing [])
  problem (endsWith atEnd 7) s!"two joins at an arm's end: {shown atEnd}" ++
    problem (inOrder arm [sp "main" [1, 0, 2], sp "main" [1, 0, 0] 5, sp "main" [1, 0, 1] 5, sp "main" [2]])
      s!"two joins at an arm's end: the root context arrives at {reprStr arm}" ++
    problem (eventsInOrder (traceOf atEnd) [rootEvent (.join [0]), rootEvent (.join [1])])
      "two joins at an arm's end: the joins of [0] and [1] are not in the trace in order" ++
    problem (endsWith forArg 1) s!"a join for an argument: {shown forArg}" ++
    problem (eventsInOrder (traceOf forArg) [rootEvent (.start [0]), rootEvent (.join [0]), rootEvent (.start [1]),
        rootEvent (.join [1])])
      "a join for an argument: [0] is not joined before [1] starts" ++
    problem (endsWith passes 2) s!"a join on each pass: {shown passes}" ++
    problem (eventsInOrder (traceOf passes) [rootEvent (.start [0]), rootEvent (.join [0]), rootEvent (.start [1]),
        rootEvent (.join [1])])
      "a join on each pass: each pass's context is not joined before the next starts" ++
    problem (((traceOf passes).filter fun e => match e.kind with
        | .start _ => true
        | _ => false).length == 2)
      "a join on each pass: the run does not start exactly two contexts"

/-! ## A join between adjacent calls [WAIT-3] -/

def joinBetweenCalls (earlier later : List String) : String := textOf (giveBackLines ++ [
  "fn observe(value: u8) -> result: unit pure { return unit; }",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let before = 1_u8;",
  "  let pending = spawn give_back(x: 3_u8);"] ++ earlier ++ [
  "  observe(value: before);",
  "  observe(value: pending);"] ++ later ++ [
  "  return std::process::exit_status(code: 19_u8);",
  "}"])

def checkJoinBetweenCalls (label : String) (o : Outcome SourcePt) : List String :=
  let reads := fun (name : String) (pos : SPos) (e : Event) =>
    match e.kind with
    | .access a => a.kind == .read && a.place == Place.binding ([], 0) (binderName name pos)
    | _ => false
  let steps := [reads "before" [0], rootEvent (.join [0]), reads "pending" [1]]
  problem (endsWith (some o) 19) s!"{label}: {shown (some o)}" ++
    problem (eventsInOrder (traceOf (some o)) steps) s!"{label}: expected a join between the argument reads"

#eval expectNone "WAIT-3 join between adjacent calls" <|
  match codeFor (joinBetweenCalls [] []) Fixture.params with
  | none => ["the text derives no tree"]
  | some base =>
    let code := siteCodeOf base
    checkJoinBetweenCalls "ordinary source code" (Kernel.run base {} 100) ++
      checkJoinBetweenCalls "site choice declined" (Kernel.run code {} 100) ++
      checkJoinBetweenCalls "site choice taken" (Kernel.run code overlapTaken 100)

#eval expectNone "WAIT-3 join between two runs of calls" <|
  match codeFor (joinBetweenCalls ["  observe(value: 2_u8);"] ["  observe(value: 4_u8);"]) Fixture.params with
  | none => ["the text derives no tree"]
  | some base =>
    let splitSites : List SourceSite := [{ fn := "main", first := [2], count := 2 },
      { fn := "main", first := [4], count := 2 }]
    let code := siteCodeOf base
    checkJoinBetweenCalls "site choice declined" (Kernel.run code {} 100) ++
      checkJoinBetweenCalls "site choice taken" (Kernel.run code overlapTaken 100) ++
      problem (code.sites == splitSites) s!"expected two sites, got {reprStr code.sites}"

#eval expectNone "WAIT-3 preserves a three-call run before the join" <|
  let earlier := ["  observe(value: 2_u8);", "  observe(value: 5_u8);"]
  match codeFor (joinBetweenCalls earlier ["  observe(value: 4_u8);"]) Fixture.params with
  | none => ["the text derives no tree"]
  | some base =>
    let sites := (siteCodeOf base).sites
    let expected : List SourceSite := [{ fn := "main", first := [2], count := 3 },
      { fn := "main", first := [5], count := 2 }]
    problem (sites == expected) s!"expected a three-member site followed by a two-member site, got {reprStr sites}"

/-! ## Scope exit after adjacent calls [REF-2, STOR-3]

The inner block owns a single handle. Its scalar binding supplies the last
call's argument. The control reads that binding again before leaving the
block, and both programs read the outer binding after the block. -/

def callsBeforeScopeExit (hasLaterStatement : Bool) : String := textOf ([
  "fn observe(value: u8) -> result: unit pure { return unit; }",
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let outside = 7_u8;",
  "  if 1_u8 == 1_u8 {",
  "    let cell = shared_new::<u8>(value: 0_u8);",
  "    let item = 9_u8;",
  "    observe(value: 2_u8);",
  "    observe(value: item);"] ++ (if hasLaterStatement then ["    set outside = item;"] else []) ++ [
  "  }",
  "  return std::process::exit_status(code: outside);",
  "}"])

def checkCallScopeExit (label : String) (hasLaterStatement : Bool) (members : List Bool)
    (o : Outcome SourcePt) : List String :=
  let cell := Place.binding ([], 0) (binderName "cell" [1, 0, 0])
  let item := Place.binding ([], 0) (binderName "item" [1, 0, 1])
  let outer := Place.binding ([], 0) (binderName "outside" [0])
  let obj : ObjId := ([], 0)
  let access := fun k p (e : Event) =>
    match e.kind with
    | .access a => a.kind == k && a.place == p
    | _ => false
  let scopeEnds := fun (p : Place) (e : Event) =>
    match e.kind with
    | .scopeEnd roots => roots.contains p.root
    | _ => false
  let events := traceOf (some o)
  let count := fun event => (events.filter event).length
  let ranMembers := match o with
    | .ended _ m => m.members.map fun (_, key) => key.taken
    | _ => []
  let reads := List.replicate (if hasLaterStatement then 2 else 1) (access .read item)
  let joins := if members == [true, true] then
    [rootEvent (.join [0]), rootEvent (.join [1])] else []
  -- An ordinary call receives the result its statement releases, whose binding
  -- leaves scope before those of the block the call ends; a member receives none.
  let received := if members.isEmpty && !hasLaterStatement then
    [rootEvent (.scopeEnd [Root.binding ([], 0) (hiddenName "result0" [1, 0, 3])])] else []
  let cleanup := received ++ [rootEvent (.scopeEnd [item.root, cell.root]), access .consume cell,
    rootEvent (.handleEnd obj), rootEvent (.endOfLife obj false)]
  problem (endsWith (some o) (if hasLaterStatement then 9 else 7)) s!"{label}: {shown (some o)}" ++
    problem (ranMembers == members) s!"{label}: unexpected overlap choices {reprStr ranMembers}" ++
    problem (count (scopeEnds item) == 1 && count (scopeEnds cell) == 1)
      s!"{label}: expected one scope end for each inner binding" ++
    problem (count (access .consume cell) == 1 && count (rootEvent (.handleEnd obj)) == 1)
      s!"{label}: expected one consumption and handle end for the inner owner" ++
    problem (eventsInOrder events (reads.take 1 ++ joins ++ reads.drop 1 ++ cleanup ++ [access .read outer]))
      s!"{label}: expected the uses and overlap joins before cleanup and the outer read after cleanup" ++
    problem (eventsInOrder (events.takeWhile (fun e => !scopeEnds outer e)) [access .read outer])
      s!"{label}: the outer binding must still be live after the block"

/-- After the final call's return, the executing frame and the symbolic code
release its result at the same point, reach the same cleanup point and take the
same edge out of the block. -/
private def checkCallScopeState (base : SourceCodeK) (tree : Tree) : List String :=
  let call := sp "main" [1, 0, 3]
  let expected := [binderName "item" [1, 0, 1], binderName "cell" [1, 0, 0]]
  let arrivals := (arrivalSteps (picked base {} 100 (Machine.start base))).map Prod.fst
  let mainArrivals := arrivals.filter fun a => a.frame.act == ([], 0)
  let afterCall := (mainArrivals.dropWhile fun a => a.frame.point != call).drop 1
  match base.source.fn? "main", afterCall with
  | some mainFn, returned :: released :: exited :: _ =>
    let symbolic := Fixture.sourceParams base.source (Fixture.fnInfos tree base.source)
    let edges := symEdgesOf base.params symbolic base.source mainFn
    let leaves := fun (acts : List (Act Fixture.sourceStateSetting)) =>
      acts.filterMap fun
        | .leave b => some b
        | _ => none
    problem (returned.how == .back && returned.frame.point == sp "main" [1, 0, 3] discardPhase &&
        released.how == .transfer && released.frame.point == sp "main" [1, 0, 3] 1 &&
        exited.how == .transfer && exited.frame.point == sp "main" [2])
      "expected a return to the release, a transfer to cleanup and one out of the block" ++
      match edges call, edges returned.frame.point, edges released.frame.point with
      | [entry], [release], [exit] =>
        problem (entry.dst == returned.frame.point && (leaves entry.acts).isEmpty &&
            entry.call.map (fun c => (leaves c.after).isEmpty) == some true)
          "the symbolic call must reach the same release with all bindings still live" ++
        problem (release.dst == released.frame.point && release.call.isNone && (leaves release.acts).isEmpty)
          "the symbolic release must reach the same cleanup point with all bindings still live" ++
        problem (exit.dst == exited.frame.point && exit.call.isNone &&
            leaves exit.acts == expected)
          s!"the symbolic cleanup edge must leave each inner binding once, got {reprStr (leaves exit.acts)}"
      | _, _, _ => ["expected one symbolic call edge, one release edge and one cleanup edge"]
  | _, _ => ["expected the final call and its cleanup in the ordinary execution"]

#eval expectNone "scope exit after adjacent calls" <|
  [false, true].flatMap fun hasLaterStatement =>
    let shape := if hasLaterStatement then "same-block successor" else "block tail"
    let prm := releasing [("main", binderName "cell" [1, 0, 0])]
    match treeOf (callsBeforeScopeExit hasLaterStatement) with
    | none => [s!"{shape}: the text derives no tree"]
    | some tree =>
      let base : SourceCodeK := ⟨readSource tree, prm⟩
      let site : SourceSite := { fn := "main", first := [1, 0, 2], count := 2 }
      let code : SiteCode := ⟨base, [site]⟩
      let check := fun label members => checkCallScopeExit (shape ++ ", " ++ label) hasLaterStatement members
      problem (sitePermitted prm base.source site) s!"{shape}: the site of the two calls is refused" ++
      check "ordinary source code" [] (Kernel.run base {} 100) ++
      check "site choice declined" [false, false] (Kernel.run code {} 100) ++
      check "site choice taken" [true, true] (Kernel.run code overlapTaken 100) ++
      (if hasLaterStatement then [] else checkCallScopeState base tree)

/-- The first pass reaches the next iteration from the block tail. The
second pass leaves by a break after creating a fresh owner at the same
binding position. The control inserts an assignment after the calls. -/
def callsBeforeLoopBackedge (hasLaterStatement : Bool) : String := textOf ([
  "fn observe(value: u8) -> result: unit pure { return unit; }",
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let turn = 0_u8;",
  "  loop {",
  "    let cell = shared_new::<u8>(value: turn);",
  "    if turn == 1_u8 {",
  "      break;",
  "    }",
  "    set turn = 1_u8;",
  "    observe(value: 2_u8);",
  "    observe(value: turn);"] ++ (if hasLaterStatement then ["    set turn = turn;"] else []) ++ [
  "  }",
  "  let after_loop = turn;",
  "  return std::process::exit_status(code: after_loop);",
  "}"])

#eval expectNone "scope exit before the next loop iteration" <|
  let binder := binderName "cell" [1, 0, 0]
  let cell := Place.binding ([], 0) binder
  let first : ObjId := ([], 0)
  let second : ObjId := ([], 1)
  let scopeEnd := EvKind.scopeEnd [cell.root]
  let consume := EvKind.access { kind := .consume, place := cell }
  -- Where the block's last statement is a call that received its result, that
  -- result leaves scope before the first pass's owner.
  let received := EvKind.scopeEnd [Root.binding ([], 0) (hiddenName "result0" [1, 0, 4])]
  let afterLoop := EvKind.access { kind := .write, place := Place.binding ([], 0) (binderName "after_loop" [2]) }
  let expected := fun (before : List EvKind) => [EvKind.create first] ++ before ++ [scopeEnd, consume, .handleEnd first,
    .endOfLife first false, .create second, scopeEnd, consume, .handleEnd second, .endOfLife second false,
    afterLoop]
  let prm := releasing [("main", binder)]
  let check := fun label members (before : List EvKind) (o : Outcome SourcePt) =>
    let m := match o with
      | .ended _ m | .stopped _ m | .outOfFuel m => m
    let expected := expected before
    let events := (m.trace.toList.filter fun e => e.strand == [] && expected.contains e.kind).map (·.kind)
    problem (endsWith (some o) 1) s!"{label}: {shown (some o)}" ++
      problem (m.members.map (fun (_, key) => key.taken) == members) s!"{label}: unexpected overlap choices" ++
      problem (events == expected)
        (s!"{label}: expected a scope end and release on each exit, got " ++
          s!"{(events.filter (· == scopeEnd)).length} scope ends and " ++
          s!"{(events.filter (· == .handleEnd first)).length}, " ++
          s!"{(events.filter (· == .handleEnd second)).length} ends of the first and second handles")
  match codeFor (callsBeforeLoopBackedge false) prm, codeFor (callsBeforeLoopBackedge true) prm with
  | some base, some control =>
    let site : SourceSite := { fn := "main", first := [1, 0, 3], count := 2 }
    let code : SiteCode := ⟨base, [site]⟩
    problem (sitePermitted prm base.source site) "the site of the two calls is refused" ++
    check "ordinary source code" [] [received] (Kernel.run base {} 100) ++
    check "site choice declined" [false, false] [] (Kernel.run code {} 100) ++
    check "site choice taken" [true, true] [] (Kernel.run code overlapTaken 100) ++
    check "assignment at the block tail" [] [] (Kernel.run control {} 100)
  | _, _ => ["the text derives no tree"]

#eval expectNone "scope exit after a block-tail binding" <|
  let cellName := binderName "cell" [1, 0, 0]
  let lastName := binderName "last" [1, 0, 3]
  let cell := Place.binding ([], 0) cellName
  let last := Place.binding ([], 0) lastName
  let first : ObjId := ([], 0)
  let fresh : ObjId := ([], 1)
  let consume := fun p => EvKind.access { kind := .consume, place := p }
  let check := fun (label rhs : String) (effects : List EvKind) (ends : List EvKind) (next : ObjId) =>
    let src := textOf [
      "fn echo(value: u8) -> result: u8 pure { return value; }",
      "fn main() -> status: std::process::ExitStatus pure {",
      "  let turn = 0_u8;",
      "  loop {",
      "    let cell = shared_new::<u8>(value: turn);",
      "    if turn == 1_u8 { break; }",
      "    set turn = 1_u8;",
      s!"    let last = {rhs};",
      "  }",
      "  return std::process::exit_status(code: turn);",
      "}"]
    let owners := if ends.isEmpty then [("main", cellName)] else [("main", cellName), ("main", lastName)]
    let expected := [EvKind.create first] ++ effects ++
      [.access { kind := .write, place := last }, .scopeEnd [last.root, cell.root]] ++ ends ++
      [consume cell, .handleEnd first, .endOfLife first false,
       .create next, .scopeEnd [cell.root], consume cell, .handleEnd next, .endOfLife next false]
    let o := runText src (releasing owners)
    let events := (traceOf o).filter fun e => e.strand == [] && expected.contains e.kind
    problem (endsWith o 1) s!"{label}: {shown o}" ++
      problem (events.map (·.kind) == expected)
        s!"{label}: expected the result write and ordered releases before the next iteration"
  check "function call" "echo(value: turn)" [] [] fresh ++
    check "object creation" "shared_new::<u8>(value: turn)" [.create fresh]
      [consume last, .handleEnd fresh, .endOfLife fresh false] ([], 2) ++
    check "handle share" "shared_share::<u8>(shared: &cell)" [.share first]
      [consume last, .handleEnd first] fresh

/-! ## Scope exit after initialization, starts and delivery [REF-2, STOR-3, WAIT-3]

The projected trace keeps every access to the named places, every scope end
that names one of them, and the object and strand events. Comparing the
whole projection checks multiplicity as well as order. -/

private def mainBinding (name : String) (pos : SPos) : Place :=
  Place.binding ([], 0) (binderName name pos)

private def bindingAccess (kind : AccessKind) (place : Place) : EvKind :=
  .access { kind, place }

private def scopeTrace (places : List Place) (o : Option (Outcome SourcePt)) : List EvKind :=
  (traceOf o).filterMap fun e =>
    if e.strand != [] then none
    else
      let keep := match e.kind with
        | .access a => places.contains a.place
        | .scopeEnd roots => places.any fun p => roots.contains p.root
        | .create _ | .share _ | .handleEnd _ | .endOfLife _ _ | .start _ | .join _ => true
        | _ => false
      if keep then some e.kind else none

private def checkScopeTrace (label : String) (status : Int) (places : List Place)
    (expected : List EvKind) (o : Option (Outcome SourcePt)) : List String :=
  let actual := scopeTrace places o
  let describe := fun (kind : EvKind) => match kind with
    | .access a => s!"{reprStr a.kind} {reprStr a.place.root}"
    | .scopeEnd roots => s!"scope end {reprStr roots}"
    | .create obj => s!"create {reprStr obj}"
    | .share obj => s!"share {reprStr obj}"
    | .handleEnd obj => s!"handle end {reprStr obj}"
    | .endOfLife obj received => s!"end of life {reprStr obj}, received {received}"
    | .start child => s!"start {reprStr child}"
    | .join child => s!"join {reprStr child}"
    | _ => "unexpected event"
  problem (endsWith o status) s!"{label}: {shown o}" ++
    problem (actual == expected) s!"{label}: got {actual.map describe}, expected {expected.map describe}"

private def echoLines : List String := ["fn echo(value: u8) -> result: u8 pure { return value; }"]

#eval expectNone "scope exit after initialization and starts" <|
  let cell := mainBinding "cell" [1, 0, 0]
  let item := mainBinding "item" [1, 0, 1]
  let last := mainBinding "last" [1, 0, 2]
  let after := mainBinding "after" [2]
  let first : ObjId := ([], 0)
  let fresh : ObjId := ([], 1)
  let read := bindingAccess .read
  let write := bindingAccess .write
  let consume := bindingAccess .consume
  let check := fun (label stmt : String) (bound : Bool) (useSource : String) (usePlace : Place)
      (row release activationEnd : List EvKind) =>
    [false, true].flatMap fun sameBlock =>
      let s := textOf (echoLines ++ giveBackLines ++ [
        "fn main() -> status: std::process::ExitStatus pure waits {",
        "  let seen = echo(value: 0_u8);",
        "  if seen == 0_u8 {",
        "    let cell = shared_new::<u8>(value: 0_u8);",
        "    let item = 7_u8;",
        s!"    {stmt}"] ++ (if sameBlock then [s!"    set seen = {useSource};"] else []) ++ [
        "  }",
        "  let after = seen;",
        "  return std::process::exit_status(code: after);",
        "}"])
      let ended := (if bound then [last.root] else []) ++ [item.root, cell.root]
      let uses := if sameBlock then [read usePlace] else []
      let owners := [("main", binderName "cell" [1, 0, 0])] ++
        (if release.isEmpty then [] else [("main", binderName "last" [1, 0, 2])])
      let expected := [.create first, write cell, write item] ++ row ++ uses ++
        [.scopeEnd ended] ++ release ++ [consume cell, .handleEnd first, .endOfLife first false,
          write after, read after] ++ activationEnd
      let shape := if sameBlock then "same-block successor" else "block tail"
      checkScopeTrace s!"{label}, {shape}" (if sameBlock then 7 else 0)
        [cell, item, last, after] expected (runText s (releasing owners))
  check "call initializer" "let last = echo(value: item);" true "last" last
    [read item, write last] [] [] ++
  check "object creation" "let last = shared_new::<u8>(value: item);" true "item" item
    [read item, .create fresh, write last] [consume last, .handleEnd fresh, .endOfLife fresh false] [] ++
  check "handle share" "let last = shared_share::<u8>(shared: &cell);" true "item" item
    [read cell, .share first, write last] [consume last, .handleEnd first] [] ++
  check "bound start" "let last = spawn give_back(x: item);" true "last" last
    [read item, .start [0], .join [0], write last] [] [] ++
  check "whole statement start" "spawn give_back(x: item);" false "item" item
    [read item, .start [0]] [] [.join [0]]

-- A delivery always leaves its branch. Both operands deliver to the same
-- outer binding, whose read must occur after the branch's release.
#eval expectNone "scope exit after a delivery" <|
  let cell := mainBinding "cell" [1, 0, 0]
  let item := mainBinding "item" [1, 0, 1]
  let received := mainBinding "received" [1]
  let obj : ObjId := ([], 0)
  ["item", "echo(value: item)"].flatMap fun operand =>
    let s := textOf (echoLines ++ [
      "fn main() -> status: std::process::ExitStatus pure {",
      "  let flag = echo(value: 1_u8);",
      "  let received = if flag == 1_u8 {",
      "    let cell = shared_new::<u8>(value: 0_u8);",
      "    let item = 7_u8;",
      s!"    give {operand};",
      "  } else {",
      "    give 0_u8;",
      "  }",
      "  return std::process::exit_status(code: received);",
      "}"])
    let expected := [.create obj, bindingAccess .write cell, bindingAccess .write item,
      bindingAccess .read item, bindingAccess .write received, .scopeEnd [item.root, cell.root],
      bindingAccess .consume cell, .handleEnd obj, .endOfLife obj false, bindingAccess .read received]
    checkScopeTrace operand 7 [cell, item, received] expected
      (runText s (releasing [("main", binderName "cell" [1, 0, 0])]))

-- When the initializer itself occupies the enclosing block's tail, the
-- delivery leaves both scopes and ends the receiver after the branch locals.
#eval expectNone "scope exit after a delivery crosses two blocks" <|
  let outer := mainBinding "outer" [1, 0, 0]
  let received := mainBinding "received" [1, 0, 1]
  let cell := mainBinding "cell" [1, 0, 1, 0, 0]
  let item := mainBinding "item" [1, 0, 1, 0, 1]
  let first : ObjId := ([], 0)
  let second : ObjId := ([], 1)
  let after := mainBinding "after" [2]
  let read := bindingAccess .read
  let write := bindingAccess .write
  let consume := bindingAccess .consume
  ["item", "echo(value: item)"].flatMap fun operand =>
    let s := textOf (echoLines ++ [
      "fn selected(value: u8) -> result: Bool pure { return value == 1_u8; }",
      "fn main() -> status: std::process::ExitStatus pure {",
      "  let flag = echo(value: 1_u8);",
      "  if flag == 1_u8 {",
      "    let outer = shared_new::<u8>(value: 0_u8);",
      "    let received = if selected(value: flag) {",
      "      let cell = shared_new::<u8>(value: 0_u8);",
      "      let item = 7_u8;",
      s!"      give {operand};",
      "    } else {",
      "      give 0_u8;",
      "    }",
      "  }",
      "  let after = flag;",
      "  return std::process::exit_status(code: after);",
      "}"])
    let expected := [.create first, write outer, .create second, write cell, write item, read item,
      write received, .scopeEnd [item.root, cell.root, received.root, outer.root],
      consume cell, .handleEnd second, .endOfLife second false,
      consume outer, .handleEnd first, .endOfLife first false, write after, read after]
    checkScopeTrace operand 1 [outer, received, cell, item, after] expected
      (runText s (releasing [("main", binderName "outer" [1, 0, 0]),
        ("main", binderName "cell" [1, 0, 1, 0, 0])]))

-- The receiver keeps the object alive from the branch's exit until the
-- enclosing block joins the started call and leaves its own scope.
#eval expectNone "owned delivery before an enclosing block-end join" <|
  let pending := mainBinding "pending" [1, 0, 0]
  let received := mainBinding "received" [1, 0, 1]
  let cell := mainBinding "cell" [1, 0, 1, 0, 0]
  let other := mainBinding "other" [1, 0, 1, 0, 1]
  let after := mainBinding "after" [2]
  let obj : ObjId := ([], 0)
  let read := bindingAccess .read
  let write := bindingAccess .write
  let consume := bindingAccess .consume
  let s := textOf (echoLines ++ giveBackLines ++ [
    "fn selected(value: u8) -> result: Bool pure { return value == 1_u8; }",
    "fn relay(value: Shared<u8>) -> result: Shared<u8> pure { return move value; }",
    "fn main() -> status: std::process::ExitStatus pure waits {",
    "  let flag = echo(value: 1_u8);",
    "  if flag == 1_u8 {",
    "    let pending = spawn give_back(x: flag);",
    "    let received = if selected(value: flag) {",
    "      let cell = shared_new::<u8>(value: 0_u8);",
    "      let other = shared_share::<u8>(shared: &cell);",
    "      give relay(value: move other);",
    "    } else {",
    "      let fallback = shared_new::<u8>(value: 0_u8);",
    "      give move fallback;",
    "    }",
    "  }",
    "  let after = flag;",
    "  return std::process::exit_status(code: after);",
    "}"])
  let expected := [.start [0], .create obj, write cell, read cell, .share obj, write other,
    consume other, write received, .scopeEnd [other.root, cell.root], consume cell, .handleEnd obj,
    .join [0], write pending, .scopeEnd [received.root, pending.root], consume received,
    .handleEnd obj, .endOfLife obj false, write after, read after]
  checkScopeTrace "call result" 1 [pending, received, cell, other, after] expected
    (runText s (releasing [("main", binderName "received" [1, 0, 1]),
      ("main", binderName "cell" [1, 0, 1, 0, 0])]))

-- A reference has no release action. Ending its block must still end the
-- binding exactly once, before the callee's activation returns.
#eval expectNone "local references end once on starts and deliveries" <|
  let act : ActId := ([], 1)
  let cursor := Place.binding act (binderName "cursor" [1, 0, 0])
  let received := Place.binding act (binderName "received" [1])
  let status := Root.binding act (binderName "status" [0])
  let input := Root.binding act "input"
  let result := mainBinding "result" [0]
  let read := bindingAccess .read
  let write := bindingAccess .write
  let check := fun (label : String) (body : List String) (places : List Place) (steps : List EvKind) =>
    let s := textOf (echoLines ++ giveBackLines ++ [
      "fn probe(input: u8) -> result: u8 pure waits {",
      "  let status = echo(value: input);"] ++ body ++ [
      "}",
      "fn main() -> status: std::process::ExitStatus pure waits {",
      "  let result = probe(input: 7_u8);",
      "  return std::process::exit_status(code: result);",
      "}"])
    let expected := steps ++ [write result, read result]
    let places := cursor :: result :: places
    let endCursor := .scopeEnd [cursor.root]
    match codeFor s (releasing []) with
    | none => [s!"{label}: the text derives no tree"]
    | some code =>
      checkScopeTrace label 7 places expected (some (Kernel.run code {} 80)) ++
      match (picked code {} 80 (Machine.start code)).find? (fun m =>
          m.trace.any (fun e => e.kind == endCursor)) with
      | none => [s!"{label}: the inner scope did not end"]
      | some m =>
        let suffix := (expected.dropWhile (· != endCursor)).drop 1
        checkScopeTrace s!"{label} after clearing the trace" 7 places suffix
          (some (Kernel.runFrom code {} 80 { m with trace := #[] }))
  check "whole-statement start" [
    "  if status == 7_u8 {",
    "    let cursor = &input;",
    "    spawn give_back(x: cursor^);",
    "  }",
    "  return status;"] [] [write cursor, read cursor, .start [0], .scopeEnd [cursor.root], .join [0]] ++
  check "call-valued delivery" [
    "  let received = if status == 7_u8 {",
    "    let cursor = &input;",
    "    give echo(value: cursor^);",
    "  } else {",
    "    give 0_u8;",
    "  }",
    "  return received;"] [received]
    [write cursor, read cursor, write received, .scopeEnd [cursor.root], read received,
      .scopeEnd [received.root, status, input]] ++
  check "a reference redeclared on loop reentry" [
    "  loop {",
    "    let cursor = &input;",
    "    if status == 7_u8 {",
    "      set status = 0_u8;",
    "      continue;",
    "    }",
    "    return cursor^;",
    "  }"] []
    [write cursor, .scopeEnd [cursor.root], write cursor, read cursor,
      .scopeEnd [cursor.root, status, input]]

-- The child returns after ending its inner reference. The join removes its
-- activation, whose store still holds the reference until then.
#eval expectNone "a child's local reference ends before its parent joins" <|
  let src := textOf [
    "fn observe(value: u8) -> result: unit pure { return unit; }",
    "fn probe(input: u8) -> result: u8 pure waits {",
    "  if input == 7_u8 {",
    "    let cursor = &input;",
    "    observe(value: cursor^);",
    "  }",
    "  return input;",
    "}",
    "fn main() -> status: std::process::ExitStatus pure waits {",
    "  let result = spawn probe(input: 7_u8);",
    "  return std::process::exit_status(code: result);",
    "}"]
  let child : StrandId := [0]
  let act : ActId := (child, 0)
  let cursor := Place.binding act (binderName "cursor" [0, 0, 0])
  let endsCursor := fun (e : Event) => match e.kind with
    | .scopeEnd roots => roots.contains cursor.root
    | _ => false
  let ready := fun (m : Machine SourcePt) =>
    (m.strand? child).any (·.completed) && (m.strand? []).any fun st =>
      match st.mode with
      | .joining ids _ _ => ids == [child]
      | _ => false
  match codeFor src (releasing []) with
  | none => ["the text derives no tree"]
  | some code =>
    match (picked code {} 80 (Machine.start code)).find? ready with
    | none => ["the parent did not reach the completed child's join"]
    | some before =>
      problem ((before.store.root? cursor.root).isSome && before.endedBindings.contains cursor.root)
        "the child's ended reference must still be in the store before the join" ++
      match stepBy code {} before [] with
      | none => ["the parent could not join the completed child"]
      | some after =>
        let events := after.trace.toList
        let ends := (events.filter endsCursor).map Event.strand
        problem (ends == [child]) s!"expected one cursor scope end from the child, got {reprStr ends}" ++
        problem (eventsInOrder events [
          (fun e => e.strand == child && e.kind == bindingAccess .read cursor),
          (fun e => e.strand == child && endsCursor e), rootEvent (.join child)])
          "expected the child's read and scope exit before the parent's join" ++
        problem (!after.store.acts.contains act) "the join left the child's activation in the store" ++
        problem (!(after.endedBindings.any fun
          | .binding a _ => a == act
          | _ => false)) "the join retained scope-end markers for the child's activation" ++
        problem (endsWith (some (Kernel.runFrom code {} 80 after)) 7) "the parent did not receive the result"

/-! A bound spawn joins at the block end after the last pair of calls.
Both local handles must survive until then, including the one read by
`shared_share`. -/

#eval expectNone "WAIT-3 join before scope exit after adjacent calls" <|
  let src := textOf (giveBackLines ++ [
    "fn observe(value: u8) -> result: unit pure { return unit; }",
    "fn main() -> status: std::process::ExitStatus pure waits {",
    "  if 1_u8 == 1_u8 {",
    "    let cell = shared_new::<u8>(value: 0_u8);",
    "    let second = shared_share::<u8>(shared: &cell);",
    "    let pending = spawn give_back(x: 3_u8);",
    "    observe(value: 1_u8);",
    "    observe(value: 2_u8);",
    "  }",
    "  return std::process::exit_status(code: 19_u8);",
    "}"])
  let cell := binderName "cell" [0, 0, 0]
  let second := binderName "second" [0, 0, 1]
  let obj : ObjId := ([], 0)
  let prm := releasing [("main", cell), ("main", second)]
  let access := fun kind binder =>
    rootEvent (.access { kind, place := Place.binding ([], 0) binder })
  let releaseOrder := [rootEvent (.join [0]), access .consume second,
    rootEvent (.handleEnd obj), access .consume cell, rootEvent (.handleEnd obj),
    rootEvent (.endOfLife obj false)]
  let check := fun label memberJoins (o : Outcome SourcePt) =>
    let events := traceOf (some o)
    problem (endsWith (some o) 19) s!"{label}: {shown (some o)}" ++
      problem (eventsInOrder events
        ([access .read cell, rootEvent (.share obj)] ++ memberJoins ++ releaseOrder))
        s!"{label}: expected the handle read and all joins before the two releases" ++
      problem ((events.filter (access .consume second)).length == 1 &&
          (events.filter (access .consume cell)).length == 1)
        s!"{label}: expected exactly one release per owning binding"
  match codeFor src prm with
  | none => ["the text derives no tree"]
  | some base =>
    let site : SourceSite := { fn := "main", first := [0, 0, 3], count := 2 }
    let code : SiteCode := ⟨base, [site]⟩
    problem (sitePermitted prm base.source site) "the site of the two calls is refused" ++
    check "ordinary source code" [] (Kernel.run base {} 100) ++
    check "site choice declined" [] (Kernel.run code {} 100) ++
    check "site choice taken" [rootEvent (.join [1]), rootEvent (.join [2])]
      (Kernel.run code overlapTaken 100)

/-! ## Joins of starting calls written as whole statements [WAIT-3]

The started contexts are joined when the activation that started them
leaves; its caller then reads what they wrote. The texts are the
conformance cases', and the statuses their manifest entries'. -/

/-- The text of `tests/conformance/cases/wait3-pos-join-at-activation-exit.wf`. -/
def wait3PosJoinAtActivationExit : String := textOf [
  "fn add(total: Shared<u8>, amount: u8) -> result: unit pure waits {",
  "  atomic sum = &total {",
  "    set sum^ = sum^ +wrap amount;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn fan(total: &Shared<u8>) -> result: unit reads(total) waits {",
  "  for @start (round in 0_u64..3_u64) {",
  "    let handle = shared_share::<u8>(shared: total);",
  "    spawn add(total: move handle, amount: 2_u8);",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let total = shared_new::<u8>(value: 1_u8);",
  "  fan(total: &total);",
  "  let code = 0_u8;",
  "  atomic sum = &total {",
  "    set code = sum^;",
  "  }",
  "  return std::process::exit_status(code: code);",
  "}"]

/-- The text of `tests/conformance/cases/share-pos-guard-waits-for-starter.wf`. -/
def sharePosGuardWaitsForStarter : String := textOf [
  "fn consume(cell: Shared<u8>, total: Shared<u8>) -> result: unit pure waits {",
  "  let seen = 0_u8;",
  "  atomic value = &cell when value^ != 0_u8 {",
  "    set seen = value^;",
  "  }",
  "  atomic sum = &total {",
  "    set sum^ = seen;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn run(cell: &Shared<u8>, total: &Shared<u8>) -> result: unit reads(cell), reads(total) waits {",
  "  let watched = shared_share::<u8>(shared: cell);",
  "  let summed = shared_share::<u8>(shared: total);",
  "  spawn consume(cell: move watched, total: move summed);",
  "  atomic value = &cell^ {",
  "    set value^ = 7_u8;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u8>(value: 0_u8);",
  "  let total = shared_new::<u8>(value: 0_u8);",
  "  run(cell: &cell, total: &total);",
  "  let code = 0_u8;",
  "  atomic sum = &total {",
  "    set code = sum^;",
  "  }",
  "  return std::process::exit_status(code: code);",
  "}"]

/-- The text of `tests/conformance/cases/wait3-neg-destructuring-let.wf`. -/
def wait3NegDestructuringLet : String := textOf [
  "fn halves(total: Shared<u8>) -> (low: u8, high: u8) pure waits {",
  "  let seen = 0_u8;",
  "  atomic value = &total {",
  "    set seen = value^;",
  "  }",
  "  return seen, seen +wrap 1_u8;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let total = shared_new::<u8>(value: 3_u8);",
  "  let (low, high) = spawn halves(total: move total);",
  "  let sum = low +wrap high;",
  "  return std::process::exit_status(code: sum);",
  "}"]

/-- The text of `tests/conformance/cases/wait3-neg-inside-atomic.wf`. -/
def wait3NegInsideAtomic : String := textOf [
  "fn add(total: Shared<u8>) -> result: unit pure waits {",
  "  atomic value = &total {",
  "    set value^ = value^ +wrap 1_u8;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let total = shared_new::<u8>(value: 0_u8);",
  "  let other = shared_new::<u8>(value: 0_u8);",
  "  atomic value = &total {",
  "    spawn add(total: move other);",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

/-- The text of `tests/conformance/cases/wait3-neg-spawn-in-clause.wf`. -/
def wait3NegSpawnInClause : String := textOf [
  "struct Counter {",
  "  value: u64;",
  "}",
  "",
  "fn id(value: u64) -> result: u64 pure {",
  "  return value;",
  "}",
  "",
  "fn bump(counter: &Counter, value: u64) -> result: unit writes(counter) contract {",
  "  requires spawn id(value: value) == value;",
  "} {",
  "  set counter^.value = value;",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let left = Counter(value: 0_u64);",
  "  let right = Counter(value: 0_u64);",
  "  bump(counter: &left, value: 1_u64);",
  "  bump(counter: &right, value: 2_u64);",
  "  let sum = left.value +wrap right.value;",
  "  if sum == 3_u64 {",
  "    return std::process::exit_status(code: 0_u8);",
  "  }",
  "  return std::process::exit_status(code: 1_u8);",
  "}"]

/-- The text of `tests/conformance/cases/wait3-neg-reference-parameter.wf`. -/
def wait3NegReferenceParameter : String := textOf [
  "fn close_it(factory: &std::io::HandleFactory, directory: std::fs::DirectoryRead) -> result: unit writes(factory) waits {",
  "  std::fs::close_directory(factory: factory, directory: move directory);",
  "  return unit;",
  "}",
  "",
  "fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {",
  "  let std::process::Inputs(args: unused_args, drivers: unused_driver_count, cwd: cwd_directory, stdout: unused_stdout, stderr: unused_stderr, handles: handles, stdin: unused_stdin, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;",
  "  let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;",
  "  std::fs::close_directory_write(factory: &handles, directory: move cwd_write);",
  "  spawn close_it(factory: &handles, directory: move cwd);",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

/-- The text of `tests/conformance/cases/wait3-neg-let-reference-parameter.wf`. -/
def wait3NegLetReferenceParameter : String := textOf [
  "fn weigh(factory: &std::io::HandleFactory, directory: std::fs::DirectoryRead, weight: u8) -> result: u8 writes(factory) waits {",
  "  std::fs::close_directory(factory: factory, directory: move directory);",
  "  return weight;",
  "}",
  "",
  "fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {",
  "  let std::process::Inputs(args: unused_args, drivers: unused_driver_count, cwd: cwd_directory, stdout: unused_stdout, stderr: unused_stderr, handles: handles, stdin: unused_stdin, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;",
  "  let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;",
  "  std::fs::close_directory_write(factory: &handles, directory: move cwd_write);",
  "  let weight = spawn weigh(factory: &handles, directory: move cwd, weight: 7_u8);",
  "  return std::process::exit_status(code: weight);",
  "}"]

/-- The text of `tests/conformance/cases/wait3-neg-discarded-result-without-drop.wf`. -/
def wait3NegDiscardedResultWithoutDrop : String := textOf [
  "fn keep(directory: std::fs::DirectoryRead) -> result: std::fs::DirectoryRead pure waits {",
  "  return move directory;",
  "}",
  "",
  "fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {",
  "  let std::process::Inputs(args: unused_args, drivers: unused_driver_count, cwd: cwd_directory, stdout: unused_stdout, stderr: unused_stderr, handles: unused_handles, stdin: unused_stdin, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;",
  "  let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;",
  "  std::fs::close_directory_write(factory: &unused_handles, directory: move cwd_write);",
  "  spawn keep(directory: move cwd);",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

/-- The text of `tests/conformance/cases/share-neg-nested.wf`. -/
def shareNegNested : String := textOf [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let first = shared_new::<u8>(value: 0_u8);",
  "  let second = shared_new::<u8>(value: 0_u8);",
  "  atomic outer = &first {",
  "    atomic inner = &second {",
  "      set inner^ = outer^;",
  "    }",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

/-- The text of `tests/conformance/cases/share-neg-waiting-call-in-block.wf`. -/
def shareNegWaitingCallInBlock : String := textOf [
  "fn pause(cell: Shared<u8>) -> result: unit pure waits {",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u8>(value: 0_u8);",
  "  let other = shared_share::<u8>(shared: &cell);",
  "  atomic value = &cell {",
  "    pause(cell: move other);",
  "    set value^ = 1_u8;",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

/-- The text of `tests/conformance/cases/share-neg-guard-writes.wf`. -/
def shareNegGuardWrites : String := textOf [
  "fn claim(value: &u8) -> result: Bool writes(value) repeatable {",
  "  set value^ = 1_u8;",
  "  return True();",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u8>(value: 0_u8);",
  "  atomic value = &cell when claim(value: value) {",
  "    set value^ = 2_u8;",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

/-- The text of `tests/conformance/cases/share2-pos-binding-named-only-in-invariant-stmt.wf`. -/
def share2PosBindingNamedOnlyInInvariantStmt : String := textOf [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let store = shared_map_new::<u8>(capacity: 1_u64);",
  "  let keys = key_set_new(capacity: 1_u64);",
  "  atomic es = &store[keys] {",
  "    invariant nonnegative: 0_u64 <= es^.len;",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

-- Three contexts started in `fan`'s loop each add 2 to 1; `fan` joins all
-- three before it returns, so `main` reads 7.
#eval expectNone "wait3-pos-join-at-activation-exit" <|
  let o := runText wait3PosJoinAtActivationExit (releasing [("add", "total"), ("main", binderName "total" [0])])
  problem (endsWith o 7) (shown o) ++
    problem (eventsInOrder (traceOf o) [rootEvent (.join [0]), rootEvent (.join [1]), rootEvent (.join [2]),
        isAtomicEffectOf []])
      "the three contexts are not joined before main's atomic statement"

-- The started context waits until `run` sets 7 after starting it; `run`
-- joins it at its return, not before its own atomic statement, so the run
-- ends and `main` reads the 7 the context copied.
#eval expectNone "share-pos-guard-waits-for-starter" <|
  let o := runText sharePosGuardWaitsForStarter
    (releasing [("consume", "cell"), ("consume", "total"), ("main", binderName "cell" [0]),
      ("main", binderName "total" [1])])
  problem (endsWith o 7) (shown o) ++
    problem (eventsInOrder (traceOf o) [isAtomicEffectOf [], rootEvent (.join [0]), isAtomicEffectOf []])
      "the context is not joined between run's atomic statement and main's"

/-! ## Atomic blocks left at their end [SHARE-3]

A loop, a conditional and a delivery that stay inside an atomic statement's
block reach its end, where the statement completes. Edges that leave it
before its end are in `Fixtures/LeavingAtomic.lean`. -/

/-- An atomic statement's block from `block`, after which `main` exits with
4 when the block left 4 in `seen`. -/
def atomicProgram (block : List String) : String := textOf ([
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u64>(value: 0_u64);",
  "  let seen = 0_u64;",
  "  atomic value = &cell {"] ++ block.map ("    " ++ ·) ++ [
  "  }",
  "  let code = 0_u8;",
  "  if seen == 4_u64 {",
  "    set code = 4_u8;",
  "  }",
  "  return std::process::exit_status(code: code);",
  "}"])

/-- Blocks whose edges stay inside them. -/
def staysInAtomic : List (String × List String) := [
  ("a loop left by break, then a conditional ending the block",
    ["loop {", "  set value^ = 4_u64;", "  break;", "}", "if 1_u8 == 1_u8 {", "  set seen = value^;", "}"]),
  ("a delivery to an initializer inside the block",
    ["let k = if 1_u8 == 1_u8 {", "  give 4_u64;", "} else {", "  give 5_u64;", "}", "set value^ = k;",
     "set seen = value^;"])]

#eval expectNone "an atomic block whose edges stay inside it" <|
  staysInAtomic.flatMap fun (what, block) =>
    let o := runText (atomicProgram block) (releasing [("main", binderName "cell" [0])])
    problem (endsWith o 4) s!"{what}: {shown o}"

/-- A `continue` of the counted loop around an atomic statement, inside its
block. -/
def continueFromAtomic : String := textOf [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u64>(value: 0_u64);",
  "  for @once (index in 0_u64..1_u64) {",
  "    atomic value = &cell {",
  "      set value^ = 1_u64;",
  "      continue;",
  "    }",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

/-! ## The views of chapter 12 on other programs

The texts are conformance cases and minimal programs; each expected list is
the rules of the rejections `sourceRejections` gives. The typing stands in
for part L3 as `firstCaseTyping` does, with `u8` and `u16` beside `u64` as
type arguments a state may have. -/

/-- The first case's typing, with `u8`, `u16` and `u64` as the primitive
type 0. -/
def viewTyping : SourceTyping :=
  { firstCaseTyping with
    typeOf := fun t => if t == "u8" || t == "u16" || t == "u64" then 0 else 2 }

/-- The rules of the rejections the views give a program's text. -/
def rulesOf (text : String) (ty : SourceTyping := viewTyping) : Option (List String) :=
  (sourceOf text).map fun src => (sourceRejections firstCaseParams src ty).map (·.rule)

/-- A program whose atomic statement's block writes `seen` from `value`, or
from a literal, which names no binding of the statement [SHARE-2]. -/
def atomicNaming (rhs : String) : String := textOf [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u8>(value: 0_u8);",
  "  let seen = 0_u8;",
  "  atomic value = &cell {",
  s!"    set seen = {rhs};",
  "  }",
  "  return std::process::exit_status(code: seen);",
  "}"]

/-- A program whose atomic statement names `cells` handles of one made object,
its block reading the first `read` of its bindings. -/
def atomicNamingSeveral (cells read : Nat) : String := textOf ([
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u8>(value: 0_u8);",
  "  let seen = 0_u8;",
  "  atomic " ++ ", ".intercalate ((List.range cells).map fun i => s!"v{i} = &cell") ++ " {"] ++
  (List.range read).map (fun i => s!"    set seen = v{i}^;") ++ [
  "  }",
  "  return std::process::exit_status(code: seen);",
  "}"])

/-- Typing that takes every handle but a statement's first for a read-only
handle of a state that settles once. -/
def besideSettled : SourceTyping :=
  { viewTyping with
    handle := fun _ _ i => if i == 0 then .shared else .sharedRead
    settles := fun _ _ i => i != 0 }

/-- The program of `atomicNaming "value^"` whose function does not wait [WAIT-1]. -/
def atomicWithoutWaits : String := (atomicNaming "value^").replace " waits " " "

/-- A program whose atomic statement's guard calls `is_set` on the state's
value. -/
def guardCalling : String := textOf [
  "fn is_set(x: u8) -> result: Bool pure repeatable {",
  "  return x != 0_u8;",
  "}",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let cell = shared_new::<u8>(value: 1_u8);",
  "  atomic value = &cell when is_set(x: value^) {",
  "    set value^ = 2_u8;",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

/-- A program whose repeatable function `count` calls `callee`, itself or
`plain`, which does not declare that it is repeatable [REP-1]. -/
def repeatableCalling (callee : String) : String := textOf [
  "fn plain(x: u8) -> result: u8 pure {",
  "  return x;",
  "}",
  "fn count(x: u8) -> result: u8 pure repeatable {",
  "  if x == 0_u8 {",
  "    return x;",
  "  }",
  s!"  return {callee}(x: 0_u8);",
  "}",
  "fn main() -> status: std::process::ExitStatus pure {",
  "  let r = count(x: 1_u8);",
  "  return std::process::exit_status(code: r);",
  "}"]

/-- A starting call assigned by `set`, which is neither a whole statement nor
a binding statement's right side [WAIT-3]. -/
def spawnInSet : String := textOf (giveBackLines ++ [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let r = 0_u8;",
  "  set r = spawn give_back(x: 1_u8);",
  "  return std::process::exit_status(code: r);",
  "}"])

/-- A starting call delivered by `give` to a value initializer [WAIT-3]. -/
def spawnInGive : String := textOf (giveBackLines ++ [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let r = if 1_u8 == 1_u8 {",
  "    give spawn give_back(x: 1_u8);",
  "  } else {",
  "    give 0_u8;",
  "  }",
  "  return std::process::exit_status(code: r);",
  "}"])

/-- A different SHARE-2 failure must not hide a missing guard write,
waiting call or unused state binding. -/
private def shareReason (text : String) : Option String := do
  let src ← sourceOf text
  let [r] := sourceRejections firstCaseParams src viewTyping | none
  guard (r.rule == "SHARE-2")
  return r.payload

#guard shareReason shareNegGuardWrites == some "the guard writes through value; a guard only reads"
#guard shareReason shareNegWaitingCallInBlock ==
  some "the call pause is a waiting call inside an atomic statement; make it after the statement"
#guard shareReason (atomicNaming "1_u8") ==
  some "neither the guard nor the block names a binding; remove its handle or use its state"

/-- The cases, each with the rules the views give it. -/
def viewCases : List (String × String × SourceTyping × List String) := [
  ("wait3-pos-spawn-statement", (include_str "../../tests/conformance/cases/wait3-pos-spawn-statement.wf"), viewTyping, []),
  ("wait3-pos-spawn-let", (include_str "../../tests/conformance/cases/wait3-pos-spawn-let.wf"), viewTyping, []),
  ("wait3-neg-callee-does-not-wait",
    (include_str "../../tests/conformance/cases/wait3-neg-callee-does-not-wait.wf"), viewTyping, ["WAIT-3"]),
  ("wait3-pos-join-at-activation-exit", wait3PosJoinAtActivationExit, viewTyping, []),
  ("share-pos-guard-waits-for-starter", sharePosGuardWaitsForStarter, viewTyping, []),
  ("share2-pos-binding-named-only-in-invariant-stmt", share2PosBindingNamedOnlyInInvariantStmt, viewTyping, []),
  ("wait3-neg-destructuring-let", wait3NegDestructuringLet, viewTyping, ["WAIT-3"]),
  ("wait3-neg-inside-atomic", wait3NegInsideAtomic, viewTyping, ["SHARE-2"]),
  ("wait3-neg-spawn-in-clause", wait3NegSpawnInClause, viewTyping, ["WAIT-3"]),
  ("wait3-neg-reference-parameter", wait3NegReferenceParameter, viewTyping, ["WAIT-3"]),
  ("wait3-neg-let-reference-parameter", wait3NegLetReferenceParameter, viewTyping, ["WAIT-3"]),
  ("wait3-neg-discarded-result-without-drop, with keep's result typed as having no drop property",
    wait3NegDiscardedResultWithoutDrop, { viewTyping with resultDrops := fun g => g != "keep" }, ["WAIT-3"]),
  ("share-neg-nested", shareNegNested, viewTyping, ["SHARE-2"]),
  ("share-neg-waiting-call-in-block", shareNegWaitingCallInBlock, viewTyping, ["SHARE-2"]),
  ("decision-cell-pos-cell-free-generic-guard",
    (include_str "../../tests/conformance/cases/decision-cell-pos-cell-free-generic-guard.wf"), viewTyping, []),
  ("share-neg-guard-writes", shareNegGuardWrites, viewTyping, ["SHARE-2"]),
  ("a guard that calls a repeatable function", guardCalling, viewTyping, []),
  ("a guard that calls a function that does not declare it is repeatable", guardCalling.replace " repeatable" "",
    viewTyping, ["SHARE-2"]),
  ("a repeatable function that writes a map's entry", guardCalling,
    { viewTyping with entryWrites := fun f => if f == "is_set" then ["map^[key]"] else [] }, ["REP-1"]),
  ("a repeatable function that releases a box", guardCalling,
    { viewTyping with releases := fun f => if f == "is_set" then ["Box<u8>"] else [] }, ["REP-1"]),
  ("a repeatable function that moves out of a box", guardCalling,
    { viewTyping with boxMoves := fun f => if f == "is_set" then ["boxed"] else [] }, ["REP-1"]),
  ("a function that is not repeatable and releases a box", guardCalling.replace " repeatable" "",
    { viewTyping with releases := fun _ => ["Box<u8>"] }, ["SHARE-2"]),
  ("a repeatable function that calls itself", repeatableCalling "count", viewTyping, []),
  ("a repeatable function that calls one that is not", repeatableCalling "plain", viewTyping, ["REP-1"]),
  ("an atomic block that names its binding", atomicNaming "value^", viewTyping, []),
  ("an atomic block that names no binding of its statement", atomicNaming "1_u8", viewTyping, ["SHARE-2"]),
  ("an atomic statement naming an object beside two settled states", atomicNamingSeveral 3 3, besideSettled, []),
  ("an atomic statement leaving a settled state's binding unnamed", atomicNamingSeveral 3 2, besideSettled,
    ["SHARE-2"]),
  ("an atomic statement naming two ordinary objects", atomicNamingSeveral 2 2, viewTyping, ["SHARE-2"]),
  ("an atomic statement in a function that does not wait", atomicWithoutWaits, viewTyping, ["WAIT-1"]),
  ("a starting call assigned by set", spawnInSet, viewTyping, ["WAIT-3"]),
  ("a starting call delivered by give", spawnInGive, viewTyping, ["WAIT-3"])]

#eval expectNone "views that give another verdict than the case's" <|
  viewCases.flatMap fun (what, text, ty, want) =>
    let got := rulesOf text ty
    problem (got == some want) s!"{what}: {reprStr got}, expected {reprStr want}"

end FirstCaseCorners
