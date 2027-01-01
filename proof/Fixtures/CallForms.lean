import Fixtures.FirstCaseHelpers
import Fixtures.FragmentRelations
import Whitefoot.Prelude.Cancellation
import Whitefoot.StateAcceptance
import Whitefoot.SecondCaseState
import Whitefoot.TypeProof.Storage

/-!
# Calls of functions with no source body, self-tail transfers and calls in a result list

Programs the rows of `Whitefoot/Rows.lean` run with the supplied definitions
and the host functions their calls name (`Prelude/LinkedSource.lean`), and
with the bodies of `std::time`'s cancellation functions and comparisons of
instants where they name one (`Prelude/Cancellation.lean`).
`Runs.lean` runs `caseProblems` on the text of the conformance cases it
names; the small programs here each fail under one wrong implementation.

The host's outcomes are inputs of an execution, keyed by the context and the
number of its call and not by the call's arguments, so a run that ends with a
status it was given shows nothing of the argument. `check` therefore compares
the arguments the trace records with those expected, and refuses a run where
the outcome given for a call of `exit_status` is not the status of the code
the call was passed.
-/

namespace CallForms

open Kernel Kernel.Prelude FirstCaseCorners Fixture

/-! ## Host functions and instances -/

private def hostTy (p : String) : Ty := .named (.host p) [] [] []
private def u8 : Ty := .int 8 false
private def u64 : Ty := .int 64 false
private def exitTy : Ty := hostTy "std::process::ProcessExit"
private def statusTy : Ty := hostTy "std::process::ExitStatus"
private def factoryTy : Ty := hostTy "std::fs::HandleFactory"
private def clockTy : Ty := hostTy "std::time::Clock"
private def instantTy : Ty := hostTy "std::time::Instant"

private def hostFn (name : String) (params : List (BoundaryParam Ty)) (results : List Ty) (writes : List String := [])
    (reads : List String := []) (waits : Bool := false) : Fn Ty RelClause :=
  { name, body := none, host := true,
    boundary := { params, results, waits, requires := [], ensures := [], supplied := true,
                  row := reads.map (fun x => { cat := .reads, root := x, steps := [] }) ++
                    writes.map (fun x => { cat := .writes, root := x, steps := [] }) } }

/-- The boundaries of appendix B's functions the programs call, and nine
functions of no module: one whose three results and write no other has, one
that writes through one of its two references and does not wait, one that
gives the value `exit_now` takes, three that return their first argument's
type, as an in-place update's callee does [OP-12], one of which waits and
writes through a reference beside it, one that fills a range, one whose outcome a propagation takes
[ERR-3], and one that gives a condition. -/
def hostFns : List (Fn Ty RelClause) := [
  hostFn "std::process::exit_status" [⟨"code", .owned, u8⟩] [statusTy],
  hostFn "std::process::exit_share" [⟨"exit", .ref, exitTy⟩] [exitTy] (reads := ["exit"]),
  hostFn "std::process::exit_now" [⟨"exit", .ref, exitTy⟩, ⟨"status", .owned, statusTy⟩] [.unit]
    (writes := ["exit"]) (waits := true),
  hostFn "std::fs::close_directory" [⟨"factory", .ref, factoryTy⟩, ⟨"directory", .owned, hostTy "std::fs::DirectoryRead"⟩]
    [.unit] (writes := ["factory"]) (waits := true),
  hostFn "std::fs::close_directory_write"
    [⟨"factory", .ref, factoryTy⟩, ⟨"directory", .owned, hostTy "std::fs::DirectoryWrite"⟩]
    [.unit] (writes := ["factory"]) (waits := true),
  hostFn "std::time::clock_share" [⟨"clock", .ref, clockTy⟩] [clockTy] (reads := ["clock"]),
  hostFn "std::time::now" [⟨"clock", .ref, clockTy⟩] [instantTy] (writes := ["clock"]),
  hostFn "std::time::instant_after" [⟨"instant", .owned, instantTy⟩, ⟨"nanoseconds", .owned, u64⟩] [instantTy],
  hostFn "std::time::sleep_until" [⟨"deadline", .owned, instantTy⟩, ⟨"cancel", .ref, hostTy "std::time::CancelWatch"⟩]
    [Ty.prelude "Result" [.unit, .unit]] (reads := ["cancel"]) (waits := true),
  hostFn "std::probe::triple" [⟨"left", .ref, u8⟩, ⟨"n", .owned, u8⟩, ⟨"into", .ref, u8⟩] [u8, u8, u8]
    (writes := ["into"]) (reads := ["left"]) (waits := true),
  hostFn "std::probe::stir" [⟨"left", .ref, u8⟩, ⟨"into", .ref, u8⟩] [u8] (writes := ["into"]) (reads := ["left"]),
  hostFn "std::probe::fill" [⟨"dest", .rangeRef, .run false u8⟩] [u8] (writes := ["dest"]) (waits := true),
  hostFn "std::probe::exit" [] [exitTy],
  hostFn "std::probe::attempt" [⟨"into", .ref, u8⟩, ⟨"n", .owned, u8⟩] [Ty.prelude "Result" [u8, u8]]
    (writes := ["into"]) (waits := true),
  hostFn "std::probe::below" [⟨"value", .owned, u8⟩, ⟨"by", .owned, u8⟩] [Ty.bool],
  hostFn "std::probe::step" [⟨"value", .owned, u8⟩, ⟨"by", .owned, u8⟩] [u8],
  hostFn "std::probe::settle" [⟨"old", .owned, u8⟩, ⟨"into", .ref, u8⟩] [u8] (writes := ["into"]) (waits := true),
  hostFn "std::probe::renew" [⟨"ticket", .owned, .named (.program Kernel.bundleModule "Ticket") [] [] []⟩, ⟨"by", .owned, u8⟩]
    [.named (.program Kernel.bundleModule "Ticket") [] [] []]]

/-- The provisional resolution with the prelude's functions and the host
functions as functions with no source body. -/
def callee (src : Source) (path : List String) : Callee :=
  let path := src.expand path
  let name := "::".intercalate path
  if hostFns.any (·.name == name) then .external name
  else
    match path, Fixture.callee src path with
    | ["std", "process", "Inputs"], _ => .construction 0 ["cwd", "handles", "exit", "clock"]
    | ["std", "fs", "Directory"], _ => .construction 0 ["read", "write"]
    | [n], .unresolved why => if (Prelude.function? n).isSome then .external n else .unresolved why
    | _, c => c

/-- The rows' parameters, releasing at each scope end the values the
bindings `handles` hold, each a function and a binding, with the end of every
handle in them. A whole-statement start's result is released so as well. -/
def params (handles : List (String × String)) : Kernel.RowParams :=
  { Fixture.params with
    callee
    -- `Fixture.params` gives a supplied function's result no type, so the one
    -- field of a box is found by its name, which no other type of these programs
    -- gives a field but its first.
    step := fun src s => match s.kids with
      | [.leaf _, .leaf f] =>
        if f.text == "inner" then some 0 else Fixture.params.step src s
      | _ => Fixture.params.step src s
    readOnlyTarget := fun _ _ _ => some false
    release := fun pt act gone =>
      (gone.filter fun b => handles.contains (pt.fn, b)).map fun b => (Place.binding act b, Owned.handles)
    resultRelease := fun _ _ => some Owned.handles }

/-- The parameters where typing says of each atomic statement that its first
handle may write a state that may change more than once, and that each other
is a read-only handle of a cancellation state [TYPE-12, SHARE-2]. -/
def besideCancellations (prm : Kernel.RowParams) : Kernel.RowParams :=
  { prm with
    settles := fun _ _ k => some (k != 0)
    readOnlyTarget := fun _ _ k => some (k != 0) }

/-- A selected instance: a prelude function at its type and const arguments. -/
abbrev Pick := String × List Ty × List CArg

/-- Each call of a function with no source body, in the order of the text:
a host function's, or the instance selected for this occurrence. By default
each occurrence takes the next instance. -/
def namedCalls (src : Source) (noEnd : Bool) (picks : List Pick)
    (prm : Kernel.RowParams := params []) (order : List Nat := List.range picks.length) :
    Option (List ((String × Nat) × CallName)) := do
  let sites := src.fns.flatMap fun f => f.positions.flatMap fun p =>
    match stmtAt f.body p with
    | some s => (s.stmt.own.filter (·.prod == "call")).filterMap fun c =>
        match resolveCall prm src c, (c.kids.find? (·.prod == "callee")).bind (·.tokens.head?) with
        | .external name, some t => some ((f.name, t.start), name)
        | _, _ => none
    | none => []
  let (named, used) ← sites.foldlM (init := (([] : List ((String × Nat) × CallName)), 0)) fun (done, i) (at_, name) =>
    match hostFns.find? (·.name == name) with
    | some fn => some (done ++ [(at_, .host fn (name == "std::process::exit_now" && !noEnd))], i)
    | none => do
      let idx ← order[i]?
      guard ((picks[idx]?).any (·.1 == name))
      return (done ++ [(at_, .supplied idx)], i + 1)
  guard (used == order.length && (List.range picks.length).all fun i => order.contains i)
  return named

/-- A program linked with the instances its calls name, and the parameters
its rows and views read. -/
structure Linked where
  src : Source
  prm : Kernel.RowParams
  code : LinkedCode SourcePt

/-- Link a program's text; `noEnd` takes the end of the execution off
`exit_now`, and `owners` are the bindings whose handles the bodies of the
cancellation functions release. `own` supplies the program's type declarations
for specialization. `typed` adds typing information to `params`. -/
def link (text : String) (picks : List Pick := []) (handles : List (String × String) := []) (env : Env := {})
    (noEnd : Bool := false) (owners : List (String × String × Ty) := cancellationOwners)
    (typed : Kernel.RowParams → Kernel.RowParams := id) (own : List (String × Decl) := [])
    (order : Option (List Nat) := none) : Option Linked := do
  let inv := Inventory.of own
  let src := readSource (← withInstants (← withCancellation (← treeOf text)))
  let picks := if holdsCancellation src then picks ++ cancellationInstances else picks
  let apps : List Application := picks.zipIdx.map fun ((name, types, consts), i) =>
    { id := s!"{name}#{i}", name, types, consts }
  let tc := executionCells inv env.inputs
  let prm := withCancellationReleases tc (typed (params handles)) owners
  -- A selected supplied definition takes precedence over a provisional
  -- operation row. Use the same resolution to collect sites and run them.
  let selected (src : Source) (path : List String) : Callee :=
    match prm.callee src path with
    | .operation name =>
      if picks.any (·.1 == name) then .external name else .operation name
    | other => other
  let prm := { prm with callee := selected }
  let calls ← namedCalls src noEnd picks prm (order.getD (List.range picks.length))
  let code ← LinkedCode.ofSource inv env.inputs prm src posInfo apps calls
  return { src := code.withDeclarations src calls, code,
           prm := linkedParams prm tc apps (code.definitions.map (·.fn)) calls }

/-- The code with an entry step before the source: it calls the unchanged
`main` with one value for its one parameter, which the machine's start does
not pass, and ends with its result. -/
def Linked.withInputs (l : Linked) (v : Owned) : LinkedCode SourcePt :=
  let dest := fun a => Place.binding a "%status"
  match l.src.fn? "main" with
  | some main =>
    { l.code with
      start := sp "%entry" [0]
      source := fun pt a =>
        if pt == sp "%entry" [0] then
          .finish (.call (.source (entryOf main)) (main.params.map fun x => (x, .owned v)) [dest a]
            (.source (sp "%entry" [1])))
        else if pt == sp "%entry" [1] then
          .consume (dest a) fun
            | .owned r => .finish (.ret [r])
            | _ => .outside "a status that is a reference"
        else l.code.source pt a }
  | none => l.code

/-! ## Checking an end -/

/-- The environment whose host gives these outcomes, each to a context's call
of a number, and `writes` through every call. -/
def answering (outcomes : List ((StrandId × Nat) × Owned)) (writes : List Held := []) : Env :=
  { inputs := { hostOutcome := fun s k => .owned ((outcomes.lookup (s, k)).getD .unit)
                hostWrites := fun _ _ => writes
                inputValue := fun _ _ => .owned (.int 64 false 0) } }

def codeV (n : Int) : Owned := .int 8 false n

/-- What a run shows of its host calls: each call's function and value
arguments, and each `exit_status` whose outcome is not the status of its
argument. -/
def hostCalls (t : List Event) : List (String × List Owned) :=
  t.filterMap fun e =>
    match e.kind with
    | .hostNow fn args .. | .hostCall fn args _ => some (fn, args)
    | _ => none

def wrongStatus (t : List Event) : Bool :=
  t.any fun e =>
    match e.kind with
    | .hostNow "std::process::exit_status" args _ v _ _ =>
      match args with
      | [.int 8 false c] => v != .owned (statusV c)
      | _ => true
    | _ => false

/-- Whether a value the program passes to the host, or the host gives it,
holds a handle of a shared object [HOST-3]. -/
def handlesAtHost (t : List Event) : Bool :=
  let held : Held → Bool := fun
    | .owned v => !v.handles.isEmpty
    | _ => false
  t.any fun e =>
    match e.kind with
    | .hostNow _ args _ v ws _ => args.any (!·.handles.isEmpty) || held v || ws.any held
    | .hostCall _ args _ => args.any (!·.handles.isEmpty)
    | .hostProduce _ v ws => held v || ws.any held
    | _ => false

/-- The events of a call with one argument, one outcome and one value the host
writes: of one that does not wait, and of one that waits. -/
private def callAtOnce (arg out write : Owned) : List Event :=
  [Event.mk [] (.hostNow "f" [arg] 0 (.owned out) [.owned write] []) [] false]
private def callThatWaits (arg out write : Owned) : List Event :=
  [Event.mk [] (.hostCall "f" [arg] 0) [] false, Event.mk [] (.hostProduce 0 (.owned out) [.owned write]) [] true,
   Event.mk [] (.hostResume 0) [] false]

-- A watch, a struct that holds a handle, is found as the argument, the outcome
-- and the write of each, and a struct with no handle is not.
#guard
  let plain : Owned := .agg false 0 (Parts.ofList [some .unit])
  let watch : Owned := .agg false 0 (Parts.ofList [some (.handle ([], 0))])
  [callAtOnce, callThatWaits].all fun call =>
    !handlesAtHost (call plain plain plain) && handlesAtHost (call watch plain plain) &&
      handlesAtHost (call plain watch plain) && handlesAtHost (call plain plain watch)

private def describe (o : Outcome (CallPoint SourcePt)) : String :=
  match o with
  | .ended h m => s!"ended with {reprStr (resultStatus h)}, host calls {(hostCalls m.trace.toList).map (·.1)}, {
      (hostCalls m.trace.toList).map fun c => c.2.map fun v => reprStr (statusOf (.owned v), intOf v)}"
  | .stopped stops _ => s!"stopped with {reprStr stops}"
  | .outOfFuel _ => "out of fuel"

private def endCall (n : Int) : String × List Owned := ("std::process::exit_status", [codeV n])

/-- What is wrong with a run: its end, the arguments of its host calls, an
outcome that is not the status of its argument, or a handle at the host. -/
def check (code : Option (LinkedCode SourcePt)) (env : Env) (status : Int)
    (calls : List (String × List Owned)) : List String :=
  match code with
  | none => ["the program does not link"]
  | some c =>
    match Kernel.run c env 4000 with
    | .ended h m =>
      let t := m.trace.toList
      problem (resultStatus h == some status && hostCalls t == calls && !wrongStatus t)
        (describe (.ended h m)) ++ problem (!handlesAtHost t) "the host is passed or gives a handle"
    | o => [describe o]

/-- What is wrong with a program whose one host call is `exit_status` of the
status it ends with. -/
def checkEnd (text : String) (picks : List Pick) (status : Int) (handles : List (String × String) := [])
    (typed : Kernel.RowParams → Kernel.RowParams := id) : List String :=
  let env := answering [(([], 0), statusV status)]
  check ((link text picks handles env (typed := typed)).map (·.code)) env status [endCall status]

/-- Why the running contexts of a program stop. -/
def stops (text : String) (picks : List Pick := []) (handles : List (String × String) := [])
    (owners : List (String × String × Ty) := cancellationOwners) : List String :=
  match link text picks handles (owners := owners) with
  | none => ["the program does not link"]
  | some l =>
    match Kernel.run l.code (answering []) 4000 with
    | .stopped ss _ => ss.filterMap fun s => match s.2 with
        | .stuck why => some why
        | _ => none
    | _ => []

/-! ## The conformance programs -/

private def slotsU8 (n : List CArg) : Ty := Ty.prelude "Slots" [u8] n

/-- `Inputs`, with the parts the programs name. -/
private def inputsV : Owned :=
  .agg false 0 (Parts.ofList [some (.agg false 0 (Parts.ofList [some .unit, some .unit])), some .unit, some .unit, some .unit])

private def instantV (n : Int) : Owned := .agg false 0 (Parts.ofList [some (.int 64 false n)])
private def variantV (name : String) (vs : List Owned := []) : Owned := (variantValue name vs).getD .unit

/-- `cancel-run-close-keeps-state` under a host whose clock reads 1 and then
2 around each wait: the first and the third wait reach their deadlines, and
the second, on the fired watch, is cancelled. The trace holds the calls of
the host functions alone, so no cancellation function and no comparison of
instants is one. -/
private def closeKeepsState : List ((String × List Owned) × Owned) :=
  let wait := fun (nanoseconds : Int) =>
    [(("std::time::now", []), instantV 1),
     (("std::time::instant_after", [instantV 1, .int 64 false nanoseconds]), instantV 2)]
  let reached := wait 1000000 ++
    [(("std::time::sleep_until", [instantV 2]), variantV "Ok" [.unit]),
     (("std::time::now", []), instantV 2)]
  [(("std::fs::close_directory_write", [.unit]), .unit), (("std::fs::close_directory", [.unit]), .unit)] ++
    reached ++ wait 1000000000 ++ [(("std::time::sleep_until", [instantV 2]), variantV "Err" [.unit])] ++
    reached ++ [(endCall 0, statusV 0)]

private def closing : List (String × List Owned) :=
  [("std::fs::close_directory_write", [.unit]), ("std::fs::close_directory", [.unit])]

/-- The conformance cases run from their text. -/
def caseNames : List String := [
  "own1-pos-explicit-affine-call", "pre1-pos-release-box", "wait3-pos-discarded-droppable-result",
  "share1-pos-shared-close-returns-a-droppable-state", "fn10-pos-key-set-release",
  "wait2-run-exit-from-nested-call", "wait2-run-exit-beside-false-guard", "fn1-run-calls-in-a-result-list",
  "cancel-guard-run-firing-enables", "cancel-run-close-keeps-state",
  "share2-run-readiness-beside-an-unfired-cancellation", "share2-run-one-cancellation-named-twice"]

/-- What is wrong with a case's run, given its text and the status the
overlaid verdict table gives, 0 for a case it accepts. -/
def caseProblems (name text : String) (status : Int) : List String :=
  let entered := fun (env : Env) (noEnd : Bool) => (link text [("shared_new", [u8], []), ("shared_share", [u8], [])] [] env noEnd
    <|> link text [] [] env noEnd).map (·.withInputs inputsV)
  let found := match name with
    | "own1-pos-explicit-affine-call" =>
      checkEnd text [("slots_new", [u8], [.lit 1]), ("place_back", [slotsU8 [.lit 1], u8], [])] status
    | "pre1-pos-release-box" =>
      checkEnd text [("box_slots_new", [u8], []), ("place_back", [slotsU8 [], u8], []),
        ("release", [Ty.prelude "Box" [slotsU8 []]], [])] status
    | "wait3-pos-discarded-droppable-result" => checkEnd text [("box_new", [u64], [])] status
    | "share1-pos-shared-close-returns-a-droppable-state" =>
      checkEnd text (["shared_new", "shared_share", "shared_close", "shared_share", "shared_close"].map (·, [u8], []))
        status [("release_now", "handle")]
    | "fn10-pos-key-set-release" =>
      checkEnd text [("key_set_new", [], [])] status [("walk", binderName "keys" [1])]
    | "fn1-run-calls-in-a-result-list" => checkEnd text [] status
    | "cancel-guard-run-firing-enables" =>
      checkEnd text [] status [("main", binderName "stop" [2])]
    | "share2-run-readiness-beside-an-unfired-cancellation" =>
      checkEnd text [("shared_new", [Ty.bool], []), ("shared_share", [Ty.bool], [])] status
        [("supply", "ready"), ("main", binderName "source" [0]), ("main", binderName "watch" [1]),
          ("main", binderName "stop" [2]), ("main", binderName "ready" [4])] besideCancellations
    | "share2-run-one-cancellation-named-twice" =>
      checkEnd text [("shared_new", [u8], [])] status
        [("fire", "source"), ("main", binderName "watch" [1]), ("main", binderName "stop" [2]),
          ("main", binderName "ready" [3])] besideCancellations
    | "cancel-run-close-keeps-state" =>
      let env := answering (closeKeepsState.zipIdx.map fun (c : ((String × List Owned) × Owned) × Nat) => (([], c.2), c.1.2))
      check (entered env false) env status (closeKeepsState.map fun (c : (String × List Owned) × Owned) => c.1)
    | "wait2-run-exit-from-nested-call" =>
      let env := answering [(([], 2), statusV 4), (([], 4), statusV 6)]
      let left := closing ++ [endCall 4, ("std::process::exit_now", [statusV 4])]
      check (entered env false) env status left ++
        -- Without the end the call completes, and the program goes on to
        -- add one to the 5 its caller returns.
        check (entered env true) env 6 (left ++ [endCall 6])
    | "wait2-run-exit-beside-false-guard" =>
      let env := answering [(([1], 0), statusV 1), (([], 3), statusV 0)]
      match entered env false with
      | none => ["the program does not link"]
      | some c =>
        match Kernel.run c env 4000 with
        | .ended h m =>
          let t := m.trace.toList
          problem (resultStatus h == some status && !wrongStatus t &&
              hostCalls (t.filter (·.strand == [1])) == [endCall 1, ("std::process::exit_now", [statusV 1])])
            (describe (.ended h m))
        | o => [describe o]
    | _ => ["no run of the case is stated"]
  found.map fun why => s!"calls: {name}: {why}"

/-! ## The check itself -/

def exits (n : String) : String := "  return std::process::exit_status(code: " ++ n ++ ");"
def mainOf (body : List String) (waits : String := "") : List String :=
  ["fn main() -> status: std::process::ExitStatus pure" ++ waits ++ " {"] ++ body ++ ["}"]
private def ticket : List String := ["nocopy struct Ticket {", "  value: u8;", "}", ""]

-- The outcome is the expected status and the argument is not: refused.
#guard !(check ((link (textOf (mainOf [exits "1_u8"]))).map (·.code)) (answering [(([], 0), statusV 0)]) 0
  [endCall 0]).isEmpty
#guard !(check ((link (textOf (mainOf [exits "1_u8"]))).map (·.code)) (answering [(([], 0), statusV 0)]) 0
  [endCall 1]).isEmpty

/-! ## Self-tail transfers [FN-10] -/

/-- Three transfers, each exchanging `a` and `b`: a transfer that bound one
parameter before it read the next would lose one of the two values. -/
private def swapping : String := textOf (
  ["fn turn(n: u64, a: u8, b: u8) -> r: u8 pure {", "  if n == 0_u64 {", "    let t = a *wrap 10_u8;",
   "    return t +wrap b;", "  }", "  let next = n - 1_u64;", "  return musttail turn(n: next, a: b, b: a);", "}", ""] ++
  mainOf ["  let r = turn(n: 3_u64, a: 1_u8, b: 2_u8);", exits "r"])

#eval expectNone "a transfer that exchanges two parameters" (checkEnd swapping [] 21)

/-- A transfer that forwards a reference parameter. -/
private def forwarding : String := textOf (
  ["fn last(n: u64, r: &u8) -> v: u8 reads(r) {", "  if n == 0_u64 {", "    return r^;", "  }",
   "  let next = n - 1_u64;", "  return musttail last(n: next, r: r);", "}", ""] ++
  mainOf ["  let x = 9_u8;", "  let r = last(n: 2_u64, r: &x);", exits "r"])

#eval expectNone "a transfer that forwards a reference" (checkEnd forwarding [] 9)

/-- The frames of the root context at the machines of a run. -/
private def rootFrames (text : String) (picks : List Pick := []) : List (Machine (CallPoint SourcePt) × List (Frame (CallPoint SourcePt))) :=
  match link text picks with
  | some l => (picked l.code (answering []) 4000 (Machine.start l.code)).map fun m => (m, ((m.strand? []).map (·.frames)).getD [])
  | none => []

private def inFn (name : String) (fr : Frame (CallPoint SourcePt)) : Bool :=
  match fr.point with
  | .source q => q.fn == name
  | _ => false

-- In each activation a transfer began, the parameter and the binding a path
-- rooted at it reads hold the reference `main` passed.
#guard
  let begun := (rootFrames forwarding).filterMap fun (m, frames) =>
    match frames with
    | fr :: _ => if inFn "last" fr && fr.act.2 ≥ 2 then
        some ["r", entryName "r"] |>.map (·.map fun x => m.store.get? (Place.binding fr.act x)) else none
    | _ => none
  !begun.isEmpty && begun.all (· == [some (.ref (Place.binding ([], 0) (binderName "x" [0]))),
    some (.ref (Place.binding ([], 0) (binderName "x" [0])))])

/-- The most frames the root context has in a run. -/
private def depth (text : String) : Nat := ((rootFrames text).map (·.2.length)).foldl max 0

private def counting (marker : String) (n : Nat) : String := textOf (
  ["fn down(n: u64) -> r: u8 pure {", "  if n == 0_u64 {", "    return 3_u8;", "  }", "  let next = n - 1_u64;",
   s!"  return {marker}down(n: next);", "}", ""] ++
  mainOf [s!"  let r = down(n: {n}_u64);", exits "r"])

-- The frames do not grow with the transfers, and do with ordinary calls.
#guard depth (counting "musttail " 2) == depth (counting "musttail " 9)
#guard depth (counting "" 2) < depth (counting "" 9)

/-- A transfer that leaves a live handle, which its release ends. -/
private def leavingHandle : String := textOf (
  ["fn hold(n: u64) -> r: u8 pure {", "  if n == 0_u64 {", "    return 3_u8;", "  }",
   "  let cell = shared_new::<u8>(value: 1_u8);", "  let next = n - 1_u64;",
   "  return musttail hold(n: next);", "}", ""] ++
  mainOf ["  let r = hold(n: 2_u64);", exits "r"])

private def oneNew : List Pick := [("shared_new", [u8], [])]

#eval expectNone "a transfer that releases a handle"
  (checkEnd leavingHandle oneNew 3 [("hold", binderName "cell" [1])])
#guard stops leavingHandle oneNew == [whyTailRelease]

/-- A transfer after a whole-statement start, with a plain argument or with
one that moves a part. The contexts are joined first. -/
private def afterStart (part : Bool) : String := textOf (ticket ++
  ["struct Halves {", "  kept: Ticket;", "  seen: u8;", "}", "",
   "fn tick(x: u8) -> r: unit pure waits {", "  return unit;", "}", "",
   "fn go(n: u64, t: Ticket) -> r: u8 pure waits {", "  if n == 0_u64 {", "    let Ticket(value: v) = move t;",
   "    return v;", "  }", "  spawn tick(x: 1_u8);", "  let next = n - 1_u64;"] ++
  (if part then ["  let pair = Halves(kept: move t, seen: 9_u8);", "  return musttail go(n: next, t: move pair.kept);"]
   else ["  return musttail go(n: next, t: move t);"]) ++ ["}", ""] ++
  mainOf ["  let t = Ticket(value: 8_u8);", "  let r = go(n: 2_u64, t: move t);", exits "r"] " waits")

#eval expectNone "a transfer after a start" (checkEnd (afterStart false) [] 8)
#eval expectNone "a transfer after a start that moves a part" (checkEnd (afterStart true) [] 8)

-- A transfer out of an atomic block, which SHARE-2 refuses: the function
-- waits, so the block would hold a waiting call.
#guard stops (textOf (
    ["fn again(n: u64, cell: Shared<u8>) -> r: u8 pure waits {", "  atomic value = &cell {",
     "    return musttail again(n: n, cell: move cell);", "  }", "  return 0_u8;", "}", ""] ++
    mainOf ["  let cell = shared_new::<u8>(value: 1_u8);", "  let r = again(n: 1_u64, cell: move cell);", exits "r"]
      " waits")) oneNew == [whyTailInAtomic]

/-! ## Calls in every position -/

/-- Supplied calls as a delivery, an assignment's right side, a scrutinee, a
result list's expression and a condition's operand binding. -/
def everywhere : String := textOf (
  ["fn pair(b: u8) -> (boxed: Box<u8>, plain: u8) pure {", "  return box_new::<u8>(value: 30_u8), b;", "}", "",
   "fn direct(v: u8) -> boxed: Box<u8> pure {", "  return box_new::<u8>(value: v);", "}", ""] ++
  mainOf ["  let c = 1_u8 == 1_u8;",
   "  let chosen = if c {", "    give box_new::<u8>(value: 1_u8);", "  } else {",
   "    give box_new::<u8>(value: 2_u8);", "  }",
   "  let other = direct(v: 5_u8);", "  let first = other.inner;",
   "  set other = box_new::<u8>(value: 10_u8);",
   "  let (boxed, plain) = pair(b: 7_u8);",
   "  let cell = shared_new::<u8>(value: 40_u8);",
   "  let state = match shared_close::<u8>(shared: move cell) {", "    Some(value: v) => {", "      give v;", "    }",
   "    None() => {", "      give 0_u8;", "    }", "  }",
   "  let s = chosen.inner +wrap first;", "  set s = s +wrap other.inner;", "  set s = s +wrap boxed.inner;",
   "  set s = s +wrap plain;", "  set s = s +wrap state;", exits "s"] " waits")

#eval expectNone "supplied calls in every position" (checkEnd everywhere
  ((List.replicate 5 "box_new").map (·, [u8], []) ++ [("shared_new", [u8], []), ("shared_close", [u8], [])]) 93)

/-- One function at two types: the release of the instance for a box of a
handle ends the handle, which the walk of `u8`, the other instance's type,
does not reach. -/
def twoTypes : String := textOf (
  mainOf ["  let cell = shared_new::<u8>(value: 40_u8);", "  let whole = box_new::<Shared<u8>>(value: move cell);",
   "  release::<Box<Shared<u8>>>(value: move whole);", "  release::<u8>(value: 2_u8);", exits "2_u8"])

def twoPicks (swapped : Bool) : List Pick :=
  let shared := Ty.prelude "Shared" [u8]
  let rs : List Pick := [("release", [Ty.prelude "Box" [shared]], []), ("release", [u8], [])]
  [("shared_new", [u8], []), ("box_new", [shared], [])] ++ (if swapped then rs.reverse else rs)

private def allEnded (picks : List Pick) : Bool :=
  let env := answering [(([], 0), statusV 2)]
  match (link twoTypes picks [] env).map fun l => Kernel.run l.code env 4000 with
  | some (.ended _ m) => !m.objects.isEmpty && m.objects.all fun o => !o.2.live
  | _ => false

#eval expectNone "one function at two types" (checkEnd twoTypes (twoPicks false) 2)
#guard allEnded (twoPicks false)
#guard !allEnded (twoPicks true)

/-- A host call of three results into a result list's binders, which writes
through its second reference and not its first. -/
def triple : String := textOf (
  mainOf ["  let x = 1_u8;", "  let y = 2_u8;",
   "  let (a, b, c) = std::probe::triple(left: &x, n: 6_u8, into: &y);",
   "  let s = a *wrap 3_u8;", "  set s = s +wrap b;", "  set s = s *wrap 3_u8;", "  set s = s +wrap c;",
   "  set s = s +wrap x;", "  set s = s +wrap y;", exits "s"] " waits")

#eval
  let env := answering [(([], 0), .agg false 0 (Parts.ofList ([1, 2, 4].map (some ∘ codeV)))), (([], 1), statusV 70)]
    [.owned (codeV 50)]
  expectNone "a host call of three results" (check ((link triple [] [] env).map (·.code)) env 70
    [("std::probe::triple", [codeV 6]), endCall 70])

/-- A result list of a value that has no copy and one that has, and returns of
a host call's result that has copy and of a supplied call's that has not. -/
def takenBack : String := textOf (
  ["fn pair(b: u8) -> (boxed: Box<u8>, plain: u8) pure {", "  return box_new::<u8>(value: 4_u8), b;", "}", "",
   "fn stepped(v: u8) -> r: u8 pure {", "  return std::probe::step(value: v, by: 1_u8);", "}", "",
   "fn boxed(v: u8) -> b: Box<u8> pure {", "  return box_new::<u8>(value: v);", "}", ""] ++
  mainOf ["  let (x, n) = pair(b: 5_u8);", "  let m = stepped(v: n);", "  let y = boxed(v: m);",
   "  let s = x.inner +wrap y.inner;", exits "s"])

def takenBackPicks : List Pick := [("box_new", [u8], []), ("box_new", [u8], [])]

def takenBackEnv : Env := answering [(([], 0), codeV 6), (([], 1), statusV 10)]

#eval expectNone "results taken back out of hidden bindings" (check
  ((link takenBack takenBackPicks [] takenBackEnv).map (·.code)) takenBackEnv 10
  [("std::probe::step", [codeV 5, codeV 1]), endCall 10])

/-- How the functions `main` calls take values back out of the hidden bindings
of a call's result and of a list's expressions: each binding, with whether the
access is a read. -/
private def takes (t : List Event) : List (String × Bool) :=
  t.filterMap fun e =>
    match e.kind with
    | .access { kind, place := { root := .binding act x, path := [] }, .. } =>
      let base := (x.takeWhile (· != '@')).toString
      if act == ([], 0) || kind == .write || !(base == "#result" || base.startsWith "#list") then none
      else some (base, kind == .read)
    | _ => none

-- A value whose type has copy is read and any other is consumed [OWN-16].
#eval
  let found := match (link takenBack takenBackPicks [] takenBackEnv).map fun l => Kernel.run l.code takenBackEnv 4000 with
    | some (.ended _ m) => takes m.trace.toList
    | _ => []
  expectNone "how held results are taken back" <|
    problem (found == [("#list0", false), ("#list1", true), ("#result", true), ("#result", false)]) s!"found {found}"

/-- A supplied call as a whole statement, whose result no binding takes. -/
def discarding : String := textOf (mainOf ["  box_new::<u8>(value: 1_u8);", exits "3_u8"])

/-- The roots each scope end of a run lists, in order. -/
private def scopeEnds (t : List Event) : List (List Root) :=
  t.filterMap fun e =>
    match e.kind with
    | .scopeEnd roots => some roots
    | _ => none

-- The hidden slot the row releases is the binding whose scope it ends [STOR-3].
#eval
  let env := answering [(([], 0), statusV 3)]
  let ended := match (link discarding [("box_new", [u8], [])] [] env).map fun l => Kernel.run l.code env 4000 with
    | some (.ended _ m) => scopeEnds m.trace.toList
    | _ => []
  expectNone "a discarded result's slot leaves scope" <|
    problem (ended.contains [Root.binding ([], 0) (hiddenName "result" [0])]) s!"left scope: {reprStr ended}"

/-- In-place updates of a field, read, and of a binding, moved, each by a host
function [OP-12]. -/
def updating : String := textOf (ticket ++ ["struct Pair {", "  low: u8;", "  high: u8;", "}", ""] ++
  mainOf ["  let pair = Pair(low: 3_u8, high: 4_u8);", "  let t = Ticket(value: 1_u8);",
   "  set pair.high = std::probe::step(value: pair.high, by: 2_u8);",
   "  set t = std::probe::renew(ticket: move t, by: 6_u8);",
   "  let Ticket(value: v) = move t;", "  let s = pair.low *wrap 10_u8;", "  set s = s +wrap pair.high;",
   "  set s = s +wrap v;", exits "s"])

def ticketV (n : Int) : Owned := .agg false 0 (Parts.ofList [some (codeV n)])

def updatingEnv : Env :=
  answering [(([], 0), codeV 7), (([], 1), ticketV 5), (([], 2), statusV 42)]

#eval expectNone "in-place updates by host functions" (check ((link updating [] [] updatingEnv).map (·.code)) updatingEnv 42
  [("std::probe::step", [codeV 4, codeV 2]), ("std::probe::renew", [ticketV 1, codeV 6]), endCall 42])

-- The call itself writes the result at the target: at the machine the call's
-- step leaves, with no other row between, the target holds the outcome.
#guard
  match link updating [] [] updatingEnv with
  | none => false
  | some l =>
    let ms := picked l.code updatingEnv 4000 (Machine.start l.code)
    let after := fun (n : Nat) (p : Place) =>
      (ms.find? fun m => (hostCalls m.trace.toList).length == n).bind fun m => m.store.get? p
    after 1 ((Place.binding ([], 0) (binderName "pair" [0])).below [1]) == some (.owned (codeV 7)) &&
      after 2 (Place.binding ([], 0) (binderName "t" [1])) == some (.owned (ticketV 5))

-- A value where the parameter is a reference has no meaning.
#guard stops (textOf (mainOf ["  let b = slots_new::<u8, 1>();", "  place_back(window: b, value: 0_u8);", exits "0_u8"]))
  [("slots_new", [u8], [.lit 1]), ("place_back", [slotsU8 [.lit 1], u8], [])] ==
  ["an argument whose value is not of its parameter's mode"]

/-! ## Starting calls -/

def startedClose : String := textOf (
  mainOf ["  let h = shared_new::<u8>(value: 5_u8);", "  let r = spawn shared_close::<u8>(shared: move h);",
   "  let n = match r {", "    Some(value: v) => {", "      give v;", "    }", "    None() => {", "      give 0_u8;",
   "    }", "  }", exits "n"] " waits")

def closePicks : List Pick := [("shared_new", [u8], []), ("shared_close", [u8], [])]

#eval expectNone "a started close" (checkEnd startedClose closePicks 5)

/-- The rules the views of chapter 12 refuse a program under, where `u8` may be
a state. -/
private def rules (text : String) (picks : List Pick) (typing : SourceTyping := viewTyping) : Option (List String) :=
  (link text picks).map fun l => (sourceRejections l.prm l.src typing).map (·.rule)

#guard rules startedClose closePicks == some []
-- `box_new` declares no `waits`.
#guard rules (textOf (mainOf ["  let r = spawn box_new::<u8>(value: 1_u8);", exits "0_u8"] " waits"))
  [("box_new", [u8], [])] == some ["WAIT-3"]
#guard stops (textOf (["fn halves(x: u8) -> (low: u8, high: u8) pure waits {", "  return x, x;", "}", ""] ++
  mainOf ["  let (low, high) = spawn halves(x: 3_u8);", exits "low"] " waits")) ==
  ["a result list bound from no function"]

/-! ## The other readers of a callee -/

private def atomicOf (guard inner : String) : String := textOf (
  mainOf ["  let e = 0_u8;", "  let m = map_new::<u8>(capacity: 1_u64);", "  let cell = shared_new::<u8>(value: 5_u8);",
   "  atomic value = &cell" ++ guard ++ " {", inner, "  }", exits "0_u8"] " waits")

private def atomicPicks : List Pick := [("map_new", [u8], []), ("shared_new", [u8], [])]

#guard rules (atomicOf "" "    set value^ = 1_u8;") atomicPicks == some []
#guard rules (atomicOf "" "    set value^ = 1_u8;\n    std::process::exit_now(exit: &e, status: 0_u8);") atomicPicks == some ["SHARE-2"]
-- Only the chapter 12 guard conditions are tested here. map_count reads its
-- reference and is repeatable. map_clear writes through its reference and is
-- not repeatable, so its rule alone does not show that the write was read: the
-- payload must name the written argument, which is judged before the boundary.
#guard rules (atomicOf " when map_count::<u8>(map: &m)" "    set value^ = 1_u8;")
  (atomicPicks ++ [("map_count", [u8], [])]) == some []
#guard ((link (atomicOf " when map_clear::<u8>(map: &m)" "    set value^ = 1_u8;")
    (atomicPicks ++ [("map_clear", [u8], [])])).map fun l =>
  (sourceRejections l.prm l.src viewTyping).map fun r =>
    (r.rule, (r.payload.replace " " "").startsWith "theguardwritesthrough&m;")) ==
  some [("SHARE-2", true)]
-- A host function without a write is refused for its boundary alone, and a
-- comparison of stored instants, which has a body, is not [REP-1].
private def guardedBy (body : String) : String := textOf (
  ["fn passed(deadline: std::time::Instant, reading: std::time::Instant) -> result: Bool pure repeatable {",
   "  return " ++ body ++ ";", "}", "",
   "fn hold(cell: &Shared<u8>, deadline: std::time::Instant, reading: std::time::Instant) -> result: unit reads(cell) waits {",
   "  atomic value = &cell^ when passed(deadline: deadline, reading: reading) {", "    set value^ = 1_u8;", "  }",
   "  return unit;", "}", ""] ++ mainOf [exits "0_u8"])
#guard rules (guardedBy "std::time::instant_reached(deadline: deadline, instant: reading)") [] == some []
#guard rules (guardedBy "std::probe::below(value: 1_u8, by: 2_u8)") [] == some ["REP-1"]
#guard rules ((guardedBy "std::time::instant_reached(deadline: deadline, instant: reading)").replace " repeatable" "") [] ==
  some ["SHARE-2"]

/-- The same typing with no type an object's state may be. -/
private def noStates : SourceTyping :=
  { viewTyping with
    table := { firstCaseTypes with facts := fun t => { firstCaseTypes.facts t with placesAsState := false } } }

#guard rules leavingHandle oneNew noStates == some ["SHARE-1"]
#guard rules (textOf (mainOf ["  let f = frozen_new::<u8>(value: 1_u8);", "  let g = frozen_share::<u8>(frozen: &f);",
  exits "0_u8"])) [("frozen_new", [u8], []), ("frozen_share", [u8], [])] noStates == some ["SHARE-1", "SHARE-1"]

-- A code that has no edge for a returned call of a supplied function derives
-- none of what it requires, so the acceptance reports the call.
#guard
  let text := textOf ["fn whole(w: Slots<u8, 1>) -> a: Array<u8, 1> pure {",
    "  return slots_into_array::<u8, 1>(values: move w);", "}"]
  match link text [("slots_into_array", [u8], [.lit 1])] with
  | some l =>
    let none_ : SrcCode secondCaseStateSetting := { table := [], nexts := [], order := [], arrivals := [] }
    (missingCalls l.prm (secondCaseStateParams l.src) l.src none_).map (·.2) == ["slots_into_array#0"]
  | none => false

end CallForms
