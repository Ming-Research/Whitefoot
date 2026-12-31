import Lean
open Lean

/-- What `lean` does with `-o -i -c --setup`, but the files are written although
the module has errors: a declaration whose proof failed is there without it, so
that the modules after it are elaborated too. -/
unsafe def main (args : List String) : IO UInt32 := do
  let rec get (k : String) : List String → Option String
    | a :: b :: r => if a == k then some b else get k (b :: r)
    | _ => none
  let some file := args.find? (·.endsWith ".lean") | return 2
  let some setupFile := get "--setup" args | return 2
  let some olean := get "-o" args | return 2
  enableInitializersExecution
  initSearchPath (← getBuildDir)
  let setup ← ModuleSetup.load setupFile
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let opts : Options := Elab.async.set (Lean.internal.cmdlineSnapshots.set {} true) true
  let start := fun stx => do
    setup.dynlibs.forM fun d => Lean.loadDynlib d
    return .ok {
      trustLevel := 0
      package? := setup.package?
      mainModuleName := setup.name
      isModule := setup.isModule || stx.isModule
      imports := setup.imports?.getD stx.imports
      plugins := setup.plugins
      importArts := setup.importArts
      opts := opts.mergeBy (fun _ _ h => h) setup.options.toOptions }
  let snap ← Language.Lean.process start none { input with }
  let some state := Language.Lean.waitForFinalCmdState? snap | return 3
  let env := state.env
  writeModule (writeIR := true) env olean
  if let some i := get "-i" args then
    let ilean : Lean.Server.Ilean := {
      module := setup.name, directImports := Server.collectImports ⟨snap.stx⟩, references := {}, decls := {} }
    IO.FS.writeFile i (toJson ilean).compress
  if let some c := get "-c" args then
    let data ← Compiler.LCNF.emitC setup.name |>.toIO' { fileName := file, fileMap := default } { env }
    IO.FS.writeFile c data
  IO.Process.exit 0
