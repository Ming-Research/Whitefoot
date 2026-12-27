import Fixtures.CallForms
import Fixtures.SourceStatementsOnSeveral

/-!
# An atomic statement that names a cancellation beside an object [SHARE-2]

Programs whose statement names the state of a cancellation source beside its
target, linked with appendix B's bodies of the cancellation functions
(`Prelude/Cancellation.lean`). The first two texts are those of the conformance
cases `share2-run-readiness-beside-an-unfired-cancellation` and
`share2-run-one-cancellation-named-twice`, which `Runs.lean` also runs from
their files. The others differ in which state enables the guard, and each ends
otherwise.
-/

namespace CancellationBesideTesting

open Kernel Kernel.Prelude FirstCaseCorners Fixture CallForms

/-- The cancellation's object, and the statement's target. -/
private def cancelled : ObjId := ([], 0)
private def target : ObjId := ([], 1)

/-- A started context sets the target's state, and the cancellation is never
fired. -/
private def readiness (guard : String := "bor(work^, state^.fired)") : String := textOf [
  "fn supply(ready: Shared<Bool>) -> result: unit pure waits {",
  "  let yes = True();",
  "  atomic work = &ready {",
  "    set work^ = yes;",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let source = std::time::cancel_source();",
  "  let watch = std::time::cancel_watch(source: &source);",
  "  let stop = std::time::cancel_state(watch: &watch);",
  "  let no = False();",
  "  let ready = shared_new::<Bool>(value: no);",
  "  let other = shared_share::<Bool>(shared: &ready);",
  "  spawn supply(ready: move other);",
  "  let fired = True();",
  "  atomic work = &ready, state = &stop when " ++ guard ++ " {",
  "    set fired = state^.fired;",
  "  }",
  "  if fired {",
  "    return std::process::exit_status(code: 1_u8);",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

/-- `readiness` with a started context that fires the cancellation, while no
context sets the target's state. -/
private def firing : String := textOf [
  "fn fire(source: std::time::CancelSource) -> result: unit pure waits {",
  "  std::time::cancel_fire(source: &source);",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let source = std::time::cancel_source();",
  "  let watch = std::time::cancel_watch(source: &source);",
  "  let stop = std::time::cancel_state(watch: &watch);",
  "  let no = False();",
  "  let ready = shared_new::<Bool>(value: no);",
  "  spawn fire(source: move source);",
  "  let fired = True();",
  "  atomic work = &ready, state = &stop when bor(work^, state^.fired) {",
  "    set fired = state^.fired;",
  "  }",
  "  if fired {",
  "    return std::process::exit_status(code: 1_u8);",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

/-- The statement names one cancellation twice. -/
private def namedTwice : String := textOf [
  "fn fire(source: std::time::CancelSource) -> result: unit pure waits {",
  "  std::time::cancel_fire(source: &source);",
  "  return unit;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let source = std::time::cancel_source();",
  "  let watch = std::time::cancel_watch(source: &source);",
  "  let stop = std::time::cancel_state(watch: &watch);",
  "  let ready = shared_new::<u8>(value: 3_u8);",
  "  spawn fire(source: move source);",
  "  let agreed = False();",
  "  let code = 0_u8;",
  "  atomic work = &ready, first = &stop, second = &stop when first^.fired {",
  "    set agreed = second^.fired;",
  "    set code = work^;",
  "  }",
  "  if agreed {",
  "    return std::process::exit_status(code: code);",
  "  }",
  "  return std::process::exit_status(code: 0_u8);",
  "}"]

private def bools : List Pick := [("shared_new", [Ty.bool], []), ("shared_share", [Ty.bool], [])]

/-- The bindings that hold a handle where their scope ends. -/
private def supplied : List (String × String) :=
  [("supply", "ready"), ("main", binderName "source" [0]), ("main", binderName "watch" [1]),
    ("main", binderName "stop" [2]), ("main", binderName "ready" [4])]
private def fired (ready : Nat) : List (String × String) :=
  [("fire", "source"), ("main", binderName "watch" [1]), ("main", binderName "stop" [2]),
    ("main", binderName "ready" [ready])]

/-- How a run ends: its status, or none for one that does not end, the objects
it made, those still live, and the begins, effects and completions of the root
context's statement. -/
private def ending (text : String) (picks : List Pick) (handles : List (String × String)) (status : Int) :
    Option Int × Nat × Nat × List EvKind :=
  let shown := fun (m : Machine (CallPoint SourcePt)) =>
    (m.objects.length, (m.objects.filter (·.2.live)).length, SourceStatementsOnSeveral.statement m.trace.toList)
  let env := answering [(([], 0), statusV status)]
  match (link text picks handles env (typed := besideCancellations)).map fun l => Kernel.run l.code env 4000 with
  | some (.ended h m) => (statusOf h, shown m)
  | some (.stopped _ m) => (none, shown m)
  | _ => (none, 0, 0, [])

/-- The statement begins on, takes effect on and completes on each object
once, the cancellation named twice included. -/
private def onBoth : List EvKind :=
  [.atomicBegin target, .atomicBegin cancelled, .atomicEffect target true, .atomicEffect cancelled false,
   .atomicEnd target, .atomicEnd cancelled]

#eval expectNone "readiness beside an unfired cancellation" (checkEnd (readiness) bools 0 supplied besideCancellations)
#guard ending (readiness) bools supplied 0 == (some 0, 2, 0, onBoth)

-- Where the cancellation enables the guard the program ends with 1, so what
-- the case asks of its run does not hold.
#eval expectNone "a firing enables the guard"
  (checkEnd firing (bools.take 1) 1 (fired 4) besideCancellations)
#guard ending firing (bools.take 1) (fired 4) 1 == (some 1, 2, 0, onBoth)
#guard !(checkEnd firing (bools.take 1) 0 (fired 4) besideCancellations).isEmpty

-- Where the guard reads the cancellation alone, the write of the target does
-- not enable it: the statement holds both objects and waits.
#guard ending (readiness "state^.fired") bools supplied 0 ==
  (none, 2, 2, [.atomicBegin target, .atomicBegin cancelled])

#eval expectNone "one cancellation named twice"
  (checkEnd namedTwice [("shared_new", [.int 8 false], [])] 3 (fired 3) besideCancellations)
#guard ending namedTwice [("shared_new", [.int 8 false], [])] (fired 3) 3 == (some 3, 2, 0, onBoth)

end CancellationBesideTesting
