import Fixtures.ProgramReaderDefs

/-!
# Calls that wait and the declarations of their callers (WAIT-1)

The reader judges each call by the function or the instance the rows take.
`exit_now` ends the execution, and its own declaration must say that it
waits. The last control takes the word from that declaration alone.
-/

namespace Kernel.ReadProgram.Fixtures.ReaderWaits
open Kernel Kernel.ReadProgram ProgramReader
open Kernel.Modules.Fixtures.Forms (inputOf mainFile libFile)

private def word (waits : Bool) := if waits then " waits" else ""

def called (waits : Bool) := bundle ("fn work() -> done: unit pure waits {
  return unit;
}

fn main() -> result: unit pure" ++ word waits ++ " {
  work();
  return unit;
}
")

def spawned (waits : Bool) := bundle ("fn work() -> done: unit pure waits {
  return unit;
}

fn main() -> result: unit pure" ++ word waits ++ " {
  spawn work();
  return unit;
}
")

/-- The callee that waits is the actual of a function parameter. -/
def through (waits : Bool) := bundle ("fn work() -> done: unit pure waits {
  return unit;
}

fn apply<fn act() -> done: unit pure waits>() -> result: unit pure" ++ word waits ++ " {
  act();
  return unit;
}

fn main() -> result: unit pure waits {
  apply::<fn work>();
  return unit;
}
")

/-- A program that ends its execution, over the declarations of the process
module that it uses. -/
def leaving (caller target : Bool) : SourceProgram :=
  let dir := (libFile "process" "module.wfm").1
  let lines := (include_str "../../lib/std/process/module.wfm").splitOn "\n"
  let types := ["public opaque nocopy struct ExitStatus {", "}", "", "public opaque nocopy struct ProcessExit {", "}", ""]
  let ends := (lines.filter (·.startsWith "public fn exit_now(")).map fun l =>
    if target then l else l.replace " waits doc" " doc"
  inputOf (.bundle [mainFile]) [[], dir.dropLast, dir]
    [(mainFile, "fn main(exit: &std::process::ProcessExit, status: std::process::ExitStatus) -> result: unit writes(exit)" ++
        word caller ++ " {\n  std::process::exit_now(exit: exit, status: move status);\n  return unit;\n}\n"),
     ((dir.dropLast, "modules.wfg"), "pkg::process: [];\n"),
     (libFile "process" "module.wfm", "\n".intercalate (types ++ ends) ++ "\n")]

def failures (p : SourceProgram) : List String := (project (inputs p none 64) p).waitFailures.map (·.form)

/-- Whether the calls the program makes of supplied functions are resolved to
one that ends the execution, and how each declares that it waits. -/
def endings (p : SourceProgram) : List Bool :=
  let r := project (inputs p none 64) p
  r.code.base.source.fns.flatMap fun f => f.positions.flatMap fun pos =>
    (((stmtAt f.body pos).map (·.stmt.own)).getD []).filterMap fun n => do
      guard (n.prod == "call")
      let t ← instanceAt r.code.base.params f.name n
      let .host _ _ true := t.kind | none
      return t.waits

#guard failures (called true) == [] && functionChecks (R (called true)) (called true)
#guard failures (called false) == ["WAIT-1 main"]
#guard failures (spawned true) == [] && functionChecks (R (spawned true)) (spawned true)
#guard failures (spawned false) == ["WAIT-1 main"]
#guard failures (through true) == []
#guard (failures (through false)).length == 1
#guard failures (leaving true true) == [] && endings (leaving true true) == [true]
#guard failures (leaving false true) == ["WAIT-1 main"]
-- The caller declares that it waits, so only the missing word of the target fails.
#guard failures (leaving true false) == ["WAIT-1 main"] && endings (leaving true false) == [false]

end Kernel.ReadProgram.Fixtures.ReaderWaits
