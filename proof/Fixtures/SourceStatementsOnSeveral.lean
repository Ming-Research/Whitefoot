import Fixtures.LeavingAtomic
import Whitefoot.StuckOwners

/-!
# Source statements that name several handles [SHARE-2, SHARE-3]

The row of an atomic statement reads the handles it names in the order
written, begins on its target with the others beside it (`atomicChoice`), and
its guard names the binding of each. Which states settle once and which
handles are read-only are typing's to say, so these programs name states of
`u8` and the parameters of the rows say it of each handle; no function here
makes a state that settles. `CancellationBesideTesting.lean` runs programs
whose settled state is a cancellation state. Each program that runs ends with the status its
text gives by the specification, and the symbolic code covers every machine of the run
and has an edge at every point.
-/

namespace SourceStatementsOnSeveral

open Kernel FirstCaseCorners LeavingAtomic

/-- What typing says of one handle of the statement on several. -/
structure Said where
  settles : Option Bool
  readOnly : Option Bool

/-- A handle to a state that may change more than once, a read-only handle to
one that settles once, and one that may write such a state. -/
def ordinary : Said := ⟨some false, some false⟩
def settled : Said := ⟨some true, some true⟩
def settledWritable : Said := ⟨some true, some false⟩

def targetCount (src : Source) (pt : SourcePt) : Nat :=
  (((src.fn? pt.fn).bind fun f => stmtAt f.body pt.pos).map fun s => (atomicTargets s).length).getD 0

/-- The first case's parameters, with `said` of the statement that names
several handles. A statement on one names a handle that may write. -/
def saying (said : List Said) : RowParams :=
  { releasing [("supply", "ready"), ("main", binderName "ready" [0]), ("main", binderName "stop" [1]),
      ("main", binderName "second_stop" [2])] with
    settles := fun _ _ k => (said[k]?).bind (·.settles)
    readOnlyTarget := fun src pt k =>
      if targetCount src pt == 1 then some false else (said[k]?).bind (·.readOnly) }

/-- `main` makes two objects whose states are 0, starts a context that sets
the first's to 1, and executes one statement that names `handles`. -/
def program (handles guard : String) (block : List String) (shareStop : Bool := false) : String := textOf ([
  "fn supply(ready: Shared<u8>) -> result: unit pure waits {",
  "  atomic work = &ready {",
  "    set work^ = 1_u8;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let ready = shared_new::<u8>(value: 0_u8);",
  "  let stop = shared_new::<u8>(value: 0_u8);"] ++
  (if shareStop then ["  let second_stop = shared_share::<u8>(shared: &stop);"] else []) ++ [
  "  let other = shared_share::<u8>(shared: &ready);",
  "  spawn supply(ready: move other);",
  "  let seen = 9_u8;",
  s!"  atomic {handles} when {guard} \{"] ++ block ++ [
  "  }",
  "  return std::process::exit_status(code: seen);",
  "}"])

/-- The object the context sets, and the other. -/
def ready : ObjId := ([], 0)
def stop : ObjId := ([], 1)

private def takes : List String :=
  ["    let first = work^;", "    let second = state^;", "    set seen = first +wrap second;", "    set work^ = 5_u8;"]

/-- The events of the root context's statement on several objects: its begins,
its effect and its completion. -/
def statement (t : List Event) : List EvKind :=
  (t.filter (·.strand == [])).map (·.kind) |>.filter fun
    | .atomicBegin _ | .atomicEffect _ _ | .atomicEnd _ => true
    | _ => false

private def onBoth : List EvKind :=
  [.atomicBegin ready, .atomicBegin stop, .atomicEffect ready true, .atomicEffect stop false,
   .atomicEnd ready, .atomicEnd stop]

/-- A program that runs: what is said of its handles, its status and the
events of its statement. -/
private structure Trial where
  what : String
  text : String
  said : List Said
  status : Int := 1
  events : List EvKind := onBoth

private def trials : List Trial := [
  { what := "an object beside a settled state", said := [ordinary, settled],
    text := program "work = &ready, state = &stop" "work^ != state^" takes },
  { what := "a settled state named before the object", said := [settled, ordinary],
    text := program "state = &stop, work = &ready" "work^ != state^" takes },
  { what := "a settled state named twice", said := [ordinary, settled, settled],
    text := program "work = &ready, state = &stop, again = &stop" "work^ != again^" takes },
  { what := "a mutable handle beside an ordinary target", said := [ordinary, settledWritable],
    text := program "work = &ready, state = &stop" "work^ != state^" takes },
  { what := "an ordinary target after a mutable handle", said := [settledWritable, ordinary],
    text := program "state = &stop, work = &ready" "work^ != state^" takes },
  { what := "two mutable handles to settling states", said := [settledWritable, settledWritable],
    text := program "work = &ready, state = &stop" "work^ != state^" ["    set seen = work^;"] },
  { what := "one mutable handle repeated", said := [ordinary, settledWritable, settledWritable],
    text := program "work = &ready, state = &stop, again = &stop" "work^ != again^" takes },
  { what := "two mutable handles for one object", said := [ordinary, settledWritable, settledWritable],
    text := program "work = &ready, state = &stop, again = &second_stop" "work^ != again^" takes true },
  -- The one handle that may write names the target, wherever it stands.
  { what := "settled states alone, the second writable", said := [settled, settledWritable],
    text := program "state = &stop, work = &ready" "work^ != state^" takes },
  { what := "read-only handles alone", said := [settled, settled],
    text := program "state = &stop, work = &ready" "work^ != state^" ["    set seen = work^;"],
    events := [.atomicBegin stop, .atomicBegin ready, .atomicEffect stop true, .atomicEffect ready false,
      .atomicEnd stop, .atomicEnd ready] }]

#guard match atomicChoice (saying [settledWritable, ordinary]) default { fn := "main", pos := [0] } 2 with
  | .ok (1, false) => true
  | _ => false

private def coded (text : String) (said : List Said) : Option Coded :=
  (sourceOf text).map fun src =>
    let prm := saying said
    { src, prm, code := { source := src, params := prm }, sym := srcCode prm (stateParamsOf prm src) src }

#eval expectNone "statements that name several handles" <|
  trials.flatMap fun t =>
    match coded t.text t.said with
    | none => [s!"{t.what}: the text derives no tree"]
    | some c =>
      let o := some (Kernel.run c.code {} 4000)
      problem (endsWith o t.status) s!"{t.what}: {shown o}" ++
        problem (statement (traceOf o) == t.events) s!"{t.what}: another begin, effect or completion" ++
        ((covers c c.sym (picked c.code {} 4000 (Machine.start c.code))).take 2).map (s!"{t.what}: " ++ ·) ++
        problem (stopsShort c c.sym).isEmpty s!"{t.what}: no edge at {reprStr (stopsShort c c.sym)}"

/-! ## A guard that waits, and a write that is not defined -/

private def outcome (handles guard : String) (said : List Said) (block : List String := takes) :
    Option (Outcome SourcePt) :=
  runText (program handles guard block) (saying said)

private def rootStops (o : Option (Outcome SourcePt)) (why : Stop) : Bool :=
  match o with
  | some (.stopped stops _) => stops.contains ([], why)
  | _ => false

-- A guard on the state that stays 0 never lets the statement take effect,
-- whatever the context does to the other.
#guard rootStops (outcome "work = &ready, state = &stop" "state^ != 0_u8" [ordinary, settled]) (.waits (.atomic ready))
#guard rootStops (outcome "work = &ready, state = &stop" "state^ != 0_u8" [ordinary, settledWritable])
  (.waits (.atomic ready))
-- The block writes no state beside the target.
#guard rootStops (outcome "work = &ready, state = &stop" "work^ != state^" [ordinary, settledWritable]
  ["    set state^ = 1_u8;"]) (.stuck whyWriteUndefined)
#guard rootStops (outcome "work = &ready, state = &stop" "work^ != state^" [ordinary, settled] ["    set state^ = 1_u8;"])
  (.stuck whyWriteUndefined)
-- Nor any, where each handle is read-only.
#guard rootStops (outcome "state = &stop, work = &ready" "work^ != state^" [settled, settled] ["    set state^ = 1_u8;"])
  (.stuck whyWriteUndefined)

/-! ## Statements the row gives no step -/

def twoChanging := "an atomic statement naming two objects that may change more than once"

/-- What is said of the handles `work`, `state`, and why the statement has no
step. The first handle of each is the ordinary object's. -/
private def refused : List (List Said × String) := [
  ([ordinary, ordinary], twoChanging),
  ([ordinary, ⟨none, some true⟩],
    "whether the state an atomic statement's handle names settles once waits for part L3"),
  ([ordinary, ⟨some true, none⟩], "whether an atomic statement's handle is read-only waits for part L3")]

#eval expectNone "statements on several handles with no step" <|
  refused.flatMap fun (said, why) =>
    let o := outcome "work = &ready, state = &stop" "work^ != state^" said
    problem (rootStops o (.stuck why)) s!"{why}: {shown o}"

#guard refused.map (fun x => stuckOwner x.2) ==
  [some .contexts, some .unmodeled, some .unmodeled, some .unmodeled, some .unmodeled]

/-- The conformance case `share2-neg-two-objects-beside-a-cancellation`. -/
def twoObjectsBesideACancellation : String := textOf [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let source = std::time::cancel_source();",
  "  let watch = std::time::cancel_watch(source: &source);",
  "  let stop = std::time::cancel_state(watch: &watch);",
  "  let first = shared_new::<u8>(value: 0_u8);",
  "  let second = shared_new::<u8>(value: 0_u8);",
  "  atomic a = &first, state = &stop, b = &second when state^.fired {",
  "    set a^ = 1_u8;",
  "    set b^ = 2_u8;",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

private def aroundACancellation : List Said := [ordinary, settled, ordinary]

/-- Typing's part of the same for the judgment of SHARE-2. -/
private def typingOf (said : List Said) : SourceTyping :=
  { viewTyping with
    handle := fun _ _ i => if ((said[i]?).bind (·.readOnly)).getD false then .sharedRead else .shared
    settles := fun _ _ i => ((said[i]?).bind (·.settles)).getD false }

-- SHARE-2 refuses the statement, and the row at it has no step, for a reason
-- that names the two objects.
#guard rulesOf twoObjectsBesideACancellation (typingOf aroundACancellation) == some ["SHARE-2"]
#guard (sourceOf twoObjectsBesideACancellation).any fun src =>
  match sourceRowOf (saying aroundACancellation) src posInfo (sp "main" [5]) ([], 0) with
  | .outside why => why == twoChanging
  | _ => false

end SourceStatementsOnSeveral
