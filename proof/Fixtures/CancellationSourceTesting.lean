import Fixtures.CallForms

/-!
# The cancellation functions run from appendix B's bodies (#1896)

Programs that call the cancellation functions of `std::time`, linked with the
bodies appendix B gives them (`Prelude/Cancellation.lean`) and run by the
construct table's rows. Every view made of a source reads the state its firing
changes; a close ends one handle and fires nothing; a watch of `cancel_never`
never fires; a program's own function of one of the names is another one; and a
path below a module alias names what the full path does.
Each run ends with every object it made at its end.
-/

namespace CancellationSourceTesting

open Kernel Kernel.Prelude FirstCaseCorners Fixture CallForms

/-- The context `main` starts fires through `other`, if `fires`, and closes
it, while `main` waits through a view of a watch it has closed. -/
private def program (fires : Bool := true) : String := "fn firing(source: std::time::CancelSource) -> result: unit pure waits {
" ++ (if fires then "  std::time::cancel_fire(source: &source);\n" else "") ++ "  std::time::close_cancel_source(source: move source);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let source = std::time::cancel_source();
  let other = std::time::cancel_share(source: &source);
  let watch = std::time::cancel_watch(source: &source);
  let stop = std::time::cancel_state(watch: &watch);
  std::time::close_cancel_watch(watch: move watch);
  std::time::close_cancel_source(source: move source);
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

private def handles : List (String × String) := [("main", binderName "stop" [3])]

/-- How a program's run ends: its status, or none for one that does not end,
with the objects it made and those still live. -/
private def ending (text : String) (handles : List (String × String)) (status : Int)
    (owners : List (String × String × Ty) := cancellationOwners) : Option Int × Nat × Nat :=
  let live := fun (m : Machine (CallPoint SourcePt)) => (m.objects.length, (m.objects.filter (·.2.live)).length)
  let env := answering [(([], 0), statusV status)]
  match (link text [] handles env (owners := owners)).map fun l => Kernel.run l.code env 4000 with
  | some (.ended h m) => (resultStatus h, live m)
  | some (.stopped _ m) => (none, live m)
  | _ => (none, 0, 0)

private def expectEnd (what : String) (found expected : Option Int × Nat × Nat) : IO Unit :=
  expectNone what (problem (found == expected) s!"{found}, expected {expected}")

#eval expectNone "a program that is cancelled" (checkEnd program [] 7 handles)
#eval expectNone "why its contexts stop" (stops program [] handles)
#eval expectEnd "its one object ends" (ending program handles 7) (some 7, 1, 0)
-- A close whose body's scope releases nothing cannot return, and its object
-- stays live.
private def noRelease : List (String × String × Ty) :=
  cancellationOwners.filter (·.1 != "std::time::close_cancel_watch")
#eval expectEnd "a close that ends no handle" (ending program handles 7 noRelease) (none, 1, 1)
#guard stops program [] handles noRelease == [whyReturnReleaseWork]
-- Without a firing the guard is never enabled, though every source is closed,
-- and no context is stuck.
#eval expectEnd "a close fires nothing" (ending (program false) handles 7) (none, 1, 1)
#eval expectNone "its contexts wait" (stops (program false) [] handles)

/-- A read of a watch of `cancel_never`, then a wait on it, if `waits`. -/
private def never (waits : Bool) : String := "fn main() -> status: std::process::ExitStatus pure waits {
  let watch = std::time::cancel_never();
  let stop = std::time::cancel_state(watch: &watch);
  std::time::close_cancel_watch(watch: move watch);
  let code = 3_u8;
  atomic before = &stop" ++ (if waits then " when before^.fired" else "") ++ " {
    if before^.fired {
      set code = 90_u8;
    }
  }
  return std::process::exit_status(code: code);
}
"

private def neverHandles : List (String × String) := [("main", binderName "stop" [1])]

#eval expectNone "a watch that never fires" (checkEnd (never false) [] 3 neverHandles)
#eval expectEnd "its one object ends" (ending (never false) neverHandles 3) (some 3, 1, 0)
#eval expectEnd "a wait on it" (ending (never true) neverHandles 3) (none, 1, 1)
#eval expectNone "its context waits" (stops (never true) [] neverHandles)

/-- A program's own function `cancel_source` beside the module's, which it
names through an alias. -/
private def ownName : String := "alias source_of = std::time::cancel_source;

fn cancel_source() -> result: u8 pure {
  return 5_u8;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let source = source_of();
  let code = cancel_source();
  std::time::cancel_fire(source: &source);
  std::time::close_cancel_source(source: move source);
  return std::process::exit_status(code: code);
}
"

#eval expectNone "a program's own cancel_source" (checkEnd ownName [] 5)
#eval expectEnd "the module's makes the one object" (ending ownName [] 5) (some 5, 1, 0)

/-- The module's functions and a type of its below a module alias, beside one
full path. -/
private def moduleAlias : String := "alias time = std::time;

fn close(source: time::CancelSource) -> result: unit pure {
  time::close_cancel_source(source: move source);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let source = time::cancel_source();
  let watch = time::cancel_watch(source: &source);
  let stop = std::time::cancel_state(watch: &watch);
  time::close_cancel_watch(watch: move watch);
  time::cancel_fire(source: &source);
  close(source: move source);
  let code = 3_u8;
  atomic after = &stop when after^.fired {
    set code = 6_u8;
  }
  return std::process::exit_status(code: code);
}
"

private def aliasHandles : List (String × String) := [("main", binderName "stop" [2])]

#eval expectNone "paths below a module alias" (checkEnd moduleAlias [] 6 aliasHandles)
#eval expectEnd "their one object ends" (ending moduleAlias aliasHandles 6) (some 6, 1, 0)

/-- A program that names the module below an alias alone. -/
private def aliasAlone : String := "alias time = std::time;

fn main() -> status: std::process::ExitStatus pure {
  let source = time::cancel_source();
  time::close_cancel_source(source: move source);
  return std::process::exit_status(code: 2_u8);
}
"

#eval expectNone "a module alias alone" (checkEnd aliasAlone [] 2)
#eval expectEnd "its one object ends" (ending aliasAlone [] 2) (some 2, 1, 0)

end CancellationSourceTesting
