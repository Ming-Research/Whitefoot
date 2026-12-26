import Fixtures.CallForms

/-!
# Cancellation functions as bodies in the language (#1896)

The cancellation functions of `std::time` written as source and run by the
construct table's rows with the supplied definitions of the shared-object
functions they call. The reference is the text of [PRE-2]: every view made of
a source reads the state its firing changes, and a close ends one handle.
-/

namespace CancellationSourceTesting

open Kernel Kernel.Prelude FirstCaseCorners Fixture CallForms

private def stateTy : Ty := .named (.host "std::time::CancelState") [] [] []

private def library (fires : String) : String := "nocopy struct CancelState {
  fired: Bool;
}

struct CancelSource {
  state: Shared<CancelState>;
}

struct CancelWatch {
  state: SharedRead<CancelState>;
}

fn cancel_source() -> result: CancelSource pure {
  let unfired = False();
  let fresh = CancelState(fired: unfired);
  let made = shared_new::<CancelState>(value: move fresh);
  return CancelSource(state: move made);
}

fn cancel_share(source: &CancelSource) -> result: CancelSource reads(source) {
  let further = shared_share::<CancelState>(shared: &source^.state);
  return CancelSource(state: move further);
}

fn cancel_watch(source: &CancelSource) -> result: CancelWatch reads(source) {
  let further = shared_read::<CancelState>(shared: &source^.state);
  return CancelWatch(state: move further);
}

fn cancel_state(watch: &CancelWatch) -> result: SharedRead<CancelState> reads(watch) {
  return shared_read_share::<CancelState>(shared: &watch^.state);
}

fn cancel_fire(source: &CancelSource) -> result: unit writes(source) waits {
  atomic s = &source^.state {
    set s^.fired = " ++ fires ++ ";
  }
  return unit;
}

fn close_cancel_source(source: CancelSource) -> result: unit pure {
  return unit;
}

fn close_cancel_watch(watch: CancelWatch) -> result: unit pure {
  return unit;
}
"

private def program (fires : String := "True()") : String := library fires ++ "
fn firing(source: CancelSource) -> result: unit pure waits {
  cancel_fire(source: &source);
  close_cancel_source(source: move source);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let source = cancel_source();
  let other = cancel_share(source: &source);
  let watch = cancel_watch(source: &source);
  let stop = cancel_state(watch: &watch);
  close_cancel_watch(watch: move watch);
  close_cancel_source(source: move source);
  let code = 3_u8;
  atomic before = &stop {
    if before^.fired {
      set code = 90_u8;
    }
  }
  spawn firing(source: move other);
  atomic after = &stop when after^.fired {
    set code = code +wrap 4_u8;
  }
  return std::process::exit_status(code: code);
}
"

private def picks : List Pick :=
  ["shared_new", "shared_share", "shared_read", "shared_read_share"].map (·, [stateTy], [])

private def handles : List (String × String) :=
  [("close_cancel_source", "source"), ("close_cancel_watch", "watch"), ("main", binderName "stop" [3])]

/-- The objects made and those still live at the end of the run. -/
private def objects (text : String) (handles : List (String × String)) : Nat × Nat :=
  let env := answering [(([], 0), statusV 7)]
  match (link text picks handles env).map fun l => Kernel.run l.code env 4000 with
  | some (.ended _ m) => (m.objects.length, (m.objects.filter (·.2.live)).length)
  | _ => (0, 0)

#eval expectNone "what its reading lacks"
  (problem (sourceOf program).isSome "the text does not parse" ++
    problem ((sourceOf program).bind (namedCalls · false picks)).isSome "the calls do not match the instances" ++
    picks.flatMap fun p => problem (Prelude.direct p.1 (match p.1 with
      | "shared_new" => [stateTy]
      | "shared_read_share" => [Ty.prelude "SharedRead" [stateTy]]
      | _ => [Ty.prelude "Shared" [stateTy]]) p.2.1).isSome s!"no instance of {p.1}")
#eval expectNone "a program that is cancelled" (checkEnd program picks 7 handles)
#eval expectNone "why its contexts stop" (stops program picks handles)
#eval expectNone "its one object ends"
  (problem (objects program handles == (1, 0)) s!"{objects program handles}")
-- A close whose scope releases nothing does not bring the object to its end.
private def keeping : List (String × String) := handles.filter (·.1 != "close_cancel_watch")
#eval expectNone "a close that ends no handle"
  (problem (objects program keeping != (1, 0)) "the object ended")
#eval IO.println s!"a close that ends no handle: {objects program keeping}, {stops program picks keeping}, {
  checkEnd program picks 7 keeping}"
-- A firing that writes `False` never enables the guard.
#eval expectNone "a firing that changes nothing"
  (problem (!(checkEnd (program "False()") picks 7 handles).isEmpty) "the program ends")

end CancellationSourceTesting
