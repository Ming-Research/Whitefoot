import Fixtures.ProgramSource
import Whitefoot.ReadProgram.Occurrences
import Whitefoot.Prelude.Cancellation

/-! PRE-2 functions with bodies must have source units and their own calls.
The interface alone exposes the difference at the outer call boundary. -/

namespace Kernel.ReadProgram.Fixtures.HostRunSource

open Modules.Fixtures.Forms (inputOf mainFile libFile)

def fromCase (text : String) (withBodies : Bool := true) : SourceProgram :=
  let std := Modules.Reader.stdDir
  let faces := [("time", include_str "../../lib/std/time/module.wfm"),
                ("io", include_str "../../lib/std/io/module.wfm"),
                ("text", include_str "../../lib/std/text/module.wfm"),
                ("fs", include_str "../../lib/std/fs/module.wfm"),
                ("net", include_str "../../lib/std/net/module.wfm"),
                ("process", include_str "../../lib/std/process/module.wfm")]
  let graph := String.intercalate "\n" (((include_str "../../lib/std/modules.wfg").splitOn "\n").take 6) ++ "\n"
  inputOf (.bundle [mainFile]) ([[], std] ++ faces.map fun p => std ++ [p.1])
    ([(mainFile, text), ((std, "modules.wfg"), graph)] ++ (if withBodies then [Prelude.timeImplementation std] else []) ++ faces.map fun p => (libFile p.1 "module.wfm", p.2))

private def check (label text : String) (names : List String) : IO Unit := do
  let src := fromCase text
  let b := builtOf given src
  let o := outerOf b
  let time : Modules.ModId := ⟨src.stdRoot, ["time"]⟩
  let some fire := b.callables.find? (fun c => c.inst.fn == .decl time "cancel_fire")
    | throw (IO.userError s!"{label}: missing cancel_fire")
  let some handle := b.handleAt fire.name [0] 0
    | throw (IO.userError s!"{label}: missing cancellation handle")
  unless !b.relationInput.cells.readOnly handle &&
      b.atomicModules fire.name [0] 0 == some (time, time) &&
      (b.handleAt fire.name [0] 1).isNone do
    throw (IO.userError s!"{label}: wrong cancellation authority or handle ordinal")
  let interfaces := outerOf (builtOf given (fromCase text false))
  let misclassified := interfaces.calls.filterMap fun call => call.called.getRight?.map (·.inst.fn)
  for name in ["cancel_never", "close_cancel_watch"] ++ names do
    unless misclassified.contains (.decl time name) do
      throw (IO.userError s!"{label}: interface-only control did not expose {name}")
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

/- A matching filename alone, or the same text in a user file, cannot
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

end Kernel.ReadProgram.Fixtures.HostRunSource
