import Fixtures.CancellationBesideTesting

/-!
# Statements beside cancellations whose blocks end handles or are left early [EXEC-2, SHARE-2]

- The conformance case `share2-run-cancellation-handle-replaced-in-the-block`,
  whose ledger entry gives the status 4: the block replaces the only handle of
  the fired cancellation it names, and the statement keeps that state live
  until it completes.
- A statement beside two different cancellations whose block rebinds one
  binding to the other, as `share2-pos-cancellation-binding-rebound` does; the
  status follows from the text by SHARE-2 and REF-1.
- Statements on several handles left by a `break`, a `continue` and a
  `return`: each completes on every object it names (EXEC-2, SHARE-3).
- A read-only target beside a settled state is not written, and a second
  object that may change more than once is refused through a read-only handle
  too, as in `share2-neg-second-object-through-a-read-only-handle`.
-/

namespace CancellationBesideCornersTesting

open Kernel Kernel.Prelude FirstCaseCorners Fixture CallForms

private def u8 : Ty := .int 8 false

/-- The final machine of a program that ends with `status`, or what is wrong. -/
private def ended (text : String) (handles : List (String × String)) (status : Int)
    (typed : RowParams → RowParams := besideCancellations) : Except String (Machine (CallPoint SourcePt)) :=
  let env := answering [(([], 0), statusV status)]
  match link text [("shared_new", [u8], [])] handles env (typed := typed) with
  | none => .error "the program does not link"
  | some l =>
    match Kernel.run l.code env 4000 with
    | .ended _ m => .ok m
    | .stopped stops _ => .error s!"stopped with {reprStr stops}"
    | .outOfFuel _ => .error "out of fuel"

private def places (m : Machine (CallPoint SourcePt)) (is : EvKind → Bool) : List Nat :=
  (m.trace.toList.zipIdx.filter fun e => is e.1.kind).map (·.2)

/-! ## The handle replaced in the block -/

private def replaced : String := textOf [
  "fn seen_at_run(value: Bool) -> result: Bool pure {",
  "  doc \"Returns the value and promises nothing of it.\";",
  "  return value;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let source = std::time::cancel_source();",
  "  let watch = std::time::cancel_watch(source: &source);",
  "  let stop = std::time::cancel_state(watch: &watch);",
  "  std::time::cancel_fire(source: &source);",
  "  std::time::close_cancel_watch(watch: move watch);",
  "  std::time::close_cancel_source(source: move source);",
  "  let other_source = std::time::cancel_source();",
  "  let other_watch = std::time::cancel_watch(source: &other_source);",
  "  let other = std::time::cancel_state(watch: &other_watch);",
  "  let ready = shared_new::<u8>(value: 0_u8);",
  "  let during = False();",
  "  atomic work = &ready, state = &stop when state^.fired {",
  "    set stop = move other;",
  "    let scratch = std::time::cancel_source();",
  "    set during = state^.fired;",
  "    set work^ = 4_u8;",
  "  }",
  "  let after = True();",
  "  let code = 0_u8;",
  "  atomic work = &ready, state = &stop {",
  "    set after = state^.fired;",
  "    set code = work^;",
  "  }",
  "  if after {",
  "    return std::process::exit_status(code: 1_u8);",
  "  }",
  "  let observed = seen_at_run(value: during);",
  "  if observed {",
  "    return std::process::exit_status(code: code);",
  "  }",
  "  return std::process::exit_status(code: 2_u8);",
  "}"]

private def replacedHandles : List (String × String) :=
  [("main", binderName "stop" [2]), ("main", binderName "other_source" [6]), ("main", binderName "other_watch" [7]),
    ("main", binderName "ready" [9]), ("main", binderName "scratch" [11, 0, 1])]

/-- Typing's part: the assignment of `stop` displaces a handle. -/
private def displacing (prm : RowParams) : RowParams :=
  { besideCancellations prm with
    displaced := fun _ pt _ =>
      some (if pt.fn == "main" && pt.pos == [11, 0, 0] then .held Owned.handles else .vacant) }

#eval expectNone "a cancellation's handle replaced in the block"
  (checkEnd replaced [("shared_new", [u8], [])] 4 replacedHandles displacing)

-- The first cancellation ends once, after the statement whose block replaced
-- its handle completes; the program leaves no object live.
#eval expectNone "the replaced cancellation lives until the statement completes" <|
  match ended replaced replacedHandles 4 displacing with
  | .error why => [why]
  | .ok m =>
    let fired : ObjId := ([], 0)
    problem (m.objects.length == 4 && m.objects.all (!·.2.live)) "an object is live at the end" ++
      problem (match places m (· == .atomicEffect fired false), (places m (· == .atomicEnd fired)).getLast?,
          places m (· == .endOfLife fired false) with
        | [effect], some completed, [over] =>
          effect < completed && completed < over &&
            -- The block ended the last other handle before the completion.
            (places m (· == .handleEnd fired)).any fun i => effect < i && i < completed
        | _, _, _ => false) "the end of life is not after the completion"

/-! ## Two different cancellations, one binding rebound to the other -/

private def rebound : String := textOf [
  "fn raise(ready: Shared<u8>, near: std::time::CancelWatch, far: std::time::CancelWatch) -> code: u8 pure waits {",
  "  let near_state = std::time::cancel_state(watch: &near);",
  "  let far_state = std::time::cancel_state(watch: &far);",
  "  let code = 0_u8;",
  "  atomic work = &ready, stop = &near_state, other = &far_state when other^.fired {",
  "    let before = stop^.fired;",
  "    set stop = other;",
  "    let after = stop^.fired;",
  "    if after {",
  "      set code = work^;",
  "    }",
  "    if before {",
  "      set code = 9_u8;",
  "    }",
  "  }",
  "  return code;",
  "}",
  "",
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let near_source = std::time::cancel_source();",
  "  let far_source = std::time::cancel_source();",
  "  let near = std::time::cancel_watch(source: &near_source);",
  "  let far = std::time::cancel_watch(source: &far_source);",
  "  let ready = shared_new::<u8>(value: 6_u8);",
  "  std::time::cancel_fire(source: &far_source);",
  "  let code = raise(ready: move ready, near: move near, far: move far);",
  "  return std::process::exit_status(code: code);",
  "}"]

private def reboundHandles : List (String × String) :=
  [("raise", "ready"), ("raise", "near"), ("raise", "far"), ("raise", binderName "near_state" [0]),
    ("raise", binderName "far_state" [1]), ("main", binderName "near_source" [0]), ("main", binderName "far_source" [1])]

#eval expectNone "a binding rebound to another cancellation"
  (checkEnd rebound [("shared_new", [u8], [])] 6 reboundHandles besideCancellations)

#eval expectNone "a statement on three objects" <|
  match ended rebound reboundHandles 6 with
  | .error why => [why]
  | .ok m =>
    let near : ObjId := ([], 0)
    let far : ObjId := ([], 1)
    let ready : ObjId := ([], 2)
    let raised := (SourceStatementsOnSeveral.statement m.trace.toList).drop 3
    problem (raised == [.atomicBegin ready, .atomicBegin near, .atomicBegin far, .atomicEffect ready true,
      .atomicEffect near false, .atomicEffect far false, .atomicEnd ready, .atomicEnd near, .atomicEnd far])
      s!"another begin, effect or completion, of {raised.length}" ++
      problem (m.objects.length == 3 && m.objects.all (!·.2.live)) "an object is live at the end"

/-! ## Leaving the block early -/

/-- Two iterations count to 5 and continue, the third breaks, and the last
statement returns from its block. -/
private def left : String := textOf [
  "fn main() -> status: std::process::ExitStatus pure waits {",
  "  let ready = shared_new::<u8>(value: 3_u8);",
  "  let stop = shared_new::<u8>(value: 1_u8);",
  "  let seen = 0_u8;",
  "  loop {",
  "    atomic work = &ready, state = &stop {",
  "      let old = work^;",
  "      let one = state^;",
  "      if old == 5_u8 {",
  "        set seen = old +wrap one;",
  "        break;",
  "      }",
  "      let sum = old +wrap one;",
  "      set work^ = sum;",
  "      continue;",
  "    }",
  "  }",
  "  atomic work = &ready, state = &stop {",
  "    set work^ = 9_u8;",
  "    return std::process::exit_status(code: seen);",
  "  }",
  "  return std::process::exit_status(code: 1_u8);",
  "}"]

open SourceStatementsOnSeveral LeavingAtomic in
#eval expectNone "statements on two objects left early" <|
  match sourceOf left with
  | none => ["the text derives no tree"]
  | some src =>
    let prm := saying [ordinary, settled]
    let c : Coded := { src, prm, code := { source := src, params := prm }, sym := srcCode prm (stateParamsOf prm src) src }
    let o := some (Kernel.run c.code {} 4000)
    let once := [EvKind.atomicBegin ready, .atomicBegin stop, .atomicEffect ready true, .atomicEffect stop false,
      .atomicEnd ready, .atomicEnd stop]
    problem (endsWith o 6) (shown o) ++
      problem (statement (FirstCaseCorners.traceOf o) == (List.replicate 4 once).flatten)
        "a statement does not complete on each object" ++
      (covers c c.sym (picked c.code {} 4000 (Machine.start c.code))).take 2 ++
      problem (stopsShort c c.sym).isEmpty s!"no edge at {reprStr (stopsShort c c.sym)}"

/-! ## A read-only target -/

open SourceStatementsOnSeveral in
/-- An object that may change more than once, named through a read-only
handle. -/
private def view : Said := ⟨some false, some true⟩

open SourceStatementsOnSeveral in
private def outcomeOf (said : List Said) (block : List String) : Option (Outcome SourcePt) :=
  runText (program "work = &ready, state = &stop" "work^ != state^" block) (saying said)

private def stuckFor (o : Option (Outcome SourcePt)) (why : String) : Bool :=
  match o with
  | some (.stopped stops _) => stops.contains ([], .stuck why)
  | _ => false

open SourceStatementsOnSeveral in
#eval expectNone "a read-only target beside a settled state" <|
  let o := outcomeOf [view, settled] ["    set seen = work^;"]
  problem (endsWith o 1) (shown o)

open SourceStatementsOnSeveral in
#guard stuckFor (outcomeOf [view, settled] ["    set work^ = 5_u8;"]) whyWriteUndefined
open SourceStatementsOnSeveral in
#guard [[ordinary, view], [view, ordinary], [view, view]].all fun said =>
  stuckFor (outcomeOf said ["    set work^ = state^;"]) twoChanging

end CancellationBesideCornersTesting
