import Fixtures.ProgramSource
import Fixtures.SafetyControls
import Whitefoot.ReadProgram.Parallel.Defs
import Whitefoot.ReadProgram.RowInputs
import Whitefoot.Prelude.Cancellation

/-! PRE-2 functions with bodies must have source units and their own calls.
The interface alone exposes the difference at the outer call boundary. -/

namespace Kernel.ReadProgram.Fixtures.TimeBodies

open Modules.Fixtures.Forms (inputOf mainFile libFile)

private def program (text : String) : SourceProgram :=
  let std := Modules.Reader.stdDir
  let faces := [("time", include_str "../../lib/std/time/module.wfm"),
                ("io", include_str "../../lib/std/io/module.wfm"),
                ("text", include_str "../../lib/std/text/module.wfm"),
                ("fs", include_str "../../lib/std/fs/module.wfm"),
                ("net", include_str "../../lib/std/net/module.wfm"),
                ("process", include_str "../../lib/std/process/module.wfm")]
  let graph := String.intercalate "\n" (((include_str "../../lib/std/modules.wfg").splitOn "\n").take 6) ++ "\n"
  inputOf (.bundle [mainFile]) ([[], std] ++ faces.map fun p => std ++ [p.1])
    ([(mainFile, text), ((std, "modules.wfg"), graph), Prelude.timeImplementation std] ++ faces.map fun p => (libFile p.1 "module.wfm", p.2))

private def check (label text : String) (names : List String) : IO Unit := do
  let src := program text
  let b := builtOf given src
  let o := outerOf b
  let time : Modules.ModId := ⟨src.stdRoot, ["time"]⟩
  let external := o.calls.filterMap fun call => call.called.getRight?.map (·.inst.fn)
  let unread := (unreadSource given src ++ o.unread ++ (selectedOf b).unread).map (·.form)
  let mut errors : List String := []
  for name in ["cancel_never", "cancel_source", "cancel_watch", "close_cancel_watch"] ++ names do
    let ref := Modules.DeclRef.decl time name
    if external.contains ref then errors := errors ++ [s!"host call to {name}"]
    unless b.units.any (fun (u, tree) => tree.isSome && u.inst.any (·.fn == ref)) do
      errors := errors ++ [s!"missing source unit for {name}"]
    if name == "cancel_never" then
      let calls := (Modules.definitionOf b.parts.raw ref).map (fun d => d.2.2.writtenCalls.length)
      unless calls == some 2 do errors := errors ++ [s!"cancel_never calls: {reprStr calls}"]
  unless errors.isEmpty && unread.isEmpty do
    throw (IO.userError s!"{label}: {errors}, unread {reprStr (unread.take 6)}")

#eval check "redirect" (include_str "../../tests/conformance/cases/run-sysout-redirect-same-sink-order.wf") []
#eval check "deadline" (include_str "../../tests/conformance/cases/systime-run-deadline-ends-accept.wf") ["instant_reached"]

/-- A matching filename alone, or the same text in a user file, cannot
give a body the cancellation constructors. -/
#eval show IO Unit from do
  let root := Modules.Reader.stdDir
  let (file, text) := Prelude.timeImplementation root
  let some tree := ReadRecords.treeOf .source (bytesOf text) | throw (IO.userError "missing time record")
  let some changed := ReadRecords.treeOf .source (bytesOf (text.replace "False()" "True()")) |
    throw (IO.userError "invalid altered record")
  let inv := Inventory.of []
  let hidden := fun f t => ((ReadBodies.localInventory inv root f [(f,t)]).find?
    (.host "std::time::CancelState")).map (·.isOpaque)
  unless hidden file tree == some false && hidden mainFile tree == some true &&
      hidden file changed == some true && (inv.find? (.host "std::time::CancelState")).any (·.isOpaque) do
    throw (IO.userError "wrong visibility of the cancellation constructor")

/-- Exercise the executable views of the program. The other fields of
the fixture reader are unused here. No acceptance verdict is inferred. -/
private def execute (src : SourceProgram) (input : EntryStart) (expected : Owned) :
    IO (List Event) := do
  let r ← match readParallel given src with
    | .ok r => pure r
    | .error errors => throw (IO.userError s!"cannot read program bodies: {reprStr errors}")
  let reader := { SafetyControls.reader r.code.base with
    sites := fun _ => r.code.sites
    library := fun _ => r.library (fun _ _ => none) }
  let env := ({} : Env).unordered
  let some c := reader.codeFor src env.inputs | throw (IO.userError "could not link supplied definitions")
  match runFrom c env 128 (startWith c input) with
  | .ended [.owned result] m =>
    unless result == expected do throw (IO.userError "wrong return value")
    let events := m.trace.toList
    if events.any (fun e => match e.kind with
      | .hostCall .. | .hostNow .. => true
      | _ => false) then throw (IO.userError "unexpected host call")
    return events
  | .stopped stops _ => throw (IO.userError s!"stopped: {reprStr stops}")
  | .ended .. => throw (IO.userError "expected one owned result")
  | .outOfFuel _ => throw (IO.userError "run did not finish")

private def timeRun (ticks : Int) (expected : Int) : IO Unit := do
  let src := program (String.intercalate "\n" [
    "alias Instant = std::time::Instant;", "",
    "fn main(a: Instant, b: Instant) -> result: u64 pure {",
    "  let delta = std::time::nanoseconds_from(earlier: a, later: b);",
    "  let reached = std::time::instant_reached(deadline: a, instant: b);",
    "  if reached {", "    return delta;", "  }", "  return 99_u64;", "}", ""])
  let instant := fun n => Held.owned (.agg false 0 (.full (.int 64 false n) .nil))
  let _ ← execute src { args := [("a", instant 5), ("b", instant ticks)] } (.int 64 false expected)
  pure ()

#eval show IO Unit from do
  let src := program (String.intercalate "\n" [
    "fn main() -> result: u64 pure {",
    "  let watch = std::time::cancel_never();",
    "  std::time::close_cancel_watch(watch: move watch);",
    "  return 0_u64;", "}", ""])
  let events ← execute src {} (.int 64 false 0)
  let life := events.filterMap fun e => match e.kind with
    | .create o => some (o, 0)
    | .share o => some (o, 1)
    | .handleEnd o => some (o, 2)
    | .endOfLife o false => some (o, 3)
    | _ => none
  unless life == [0, 1, 2, 2, 3].map (fun k => (([], 0), k)) do
    throw (IO.userError s!"wrong cancellation lifetime: {reprStr life}")

#eval timeRun 8 3
#eval timeRun 4 99

#eval show IO Unit from do
  let src := bundle (String.intercalate "\n" [
    "fn main() -> result: u64 pure {",
    "  let w = slots_new::<u64, 4>();",
    "  place_back(window: &w, value: 1_u64);",
    "  clear(window: &w);",
    "  return w.len;", "}", ""])
  let events ← execute src {} (.int 64 false 0)
  let windows := events.filterMap fun e => match e.kind with
    | .window b => b.operation.map fun op => (op, b.direct, b.changes.map fun w => (w.len, w.cap))
    | _ => none
  unless windows == [(.placeBack, true, [(1, 4)]), (.clear, true, [(0, 4)])] do
    throw (IO.userError s!"wrong window changes: {reprStr windows}")

end Kernel.ReadProgram.Fixtures.TimeBodies
