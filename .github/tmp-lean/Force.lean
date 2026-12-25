import Lean
open Lean Elab

-- `force MODULE FILE OLEAN`: elaborates FILE, prints its errors and warnings,
-- and writes the olean also when a proof failed.
unsafe def main (args : List String) : IO UInt32 := do
  let [mod, file, out] := args | return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let input ← IO.FS.readFile file
  let opts : Options := Options.empty.setBool `autoImplicit false
  let ctx := Parser.mkInputContext input file
  let (header, state, messages) ← Parser.parseHeader ctx
  let (env, messages) ← processHeader header opts messages ctx (mainModule := mod.toName)
  let env := env.setMainModule mod.toName
  let done ← IO.processCommands ctx state (Command.mkState env messages opts)
  for m in done.commandState.messages.toList do
    unless m.severity matches .information do
      let text ← m.data.toString
      let tag := if m.severity matches .error then "error" else "warning"
      IO.println s!"{file}:{m.pos.line}:{m.pos.column}: {tag}: {text.take 2500}"
  writeModule done.commandState.env out
  return 0
