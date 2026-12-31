import Lean
-- Elaborates one module, prints its messages and writes its `.olean` even when
-- the module has errors, so that the modules importing it can be judged too.
open Lean Elab

def constantHash (h : UInt64) (n : Name) (c : ConstantInfo) : UInt64 :=
  match c with
  | .thmInfo t => if n.isInternalDetail then h else h + mixHash n.hash t.type.hash
  | c =>
    let value : UInt64 := match c.value? (allowOpaque := true) with
      | some (v : Expr) => v.hash
      | none => 7
    h + mixHash (mixHash n.hash c.type.hash) value

/-- What a module importing this one can see of its declarations. -/
def interfaceHash (env : Environment) : UInt64 :=
  env.constants.foldStage2 constantHash 0

unsafe def main (args : List String) : IO UInt32 := do
  let [mod, file, olean, hashFile] := args | throw (IO.userError "MODULE FILE OLEAN HASH")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let name := mod.toName
  let inputCtx := Parser.mkInputContext input file
  let opts : Options := ({} : Options).setBool `autoImplicit false
  let opts := Lean.internal.cmdlineSnapshots.setIfNotSet opts true
  let opts := Elab.async.setIfNotSet opts true
  let ctx := { inputCtx with }
  let snap ← Language.Lean.process (fun stx => return .ok {
      imports := stx.imports
      isModule := stx.isModule
      mainModuleName := name, opts, trustLevel := 0, plugins := #[] }) none ctx
  let snaps := Language.toSnapshotTree snap
  let hasErrors ← snaps.runAndReport opts false {}
  let some cmdState := Language.Lean.waitForFinalCmdState? snap | return 2
  let env := cmdState.env
  writeModule env olean
  IO.FS.writeFile hashFile (toString (interfaceHash env))
  Runtime.forget snaps
  return if hasErrors then 1 else 0
