import Lean
/-!
Writes what a module with errors still holds, so that the modules that import it
can be compiled (`.github/proof-past.sh`). It takes the arguments Lake gives `lean`
and does what `Lean.Elab.runFrontend` does, but writes the module's files all the
same and prints nothing.
-/
open Lean Elab
partial def args (r : List String) (m : List (String × String)) : List (String × String) :=
  match r with
  | "--json" :: r => args r m
  | k :: r => if k.startsWith "-" then
      match r with
      | v :: r => if k.length > 2 && !k.startsWith "--" then args (v :: r) m else args r ((k, v) :: m)
      | [] => m
    else args r (("file", k) :: m)
  | [] => m
unsafe def main (a : List String) : IO Unit := do
  let m := args a []
  let get k := (m.lookup k).getD ""
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let file := get "file"
  let setup ← ModuleSetup.load (get "--setup")
  let ctx := Parser.mkInputContext (← IO.FS.readFile file) file
  let opts := Elab.async.set (Lean.internal.cmdlineSnapshots.set {} true) true
  let head (stx : HeaderSyntax) : Language.ProcessingT IO (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult) := do
    setup.dynlibs.forM (Lean.loadDynlib ·)
    return .ok {
      trustLevel := 0, package? := setup.package?, mainModuleName := setup.name
      isModule := setup.isModule || stx.isModule, imports := setup.imports?.getD stx.imports
      plugins := setup.plugins, importArts := setup.importArts
      opts := opts.mergeBy (fun _ _ h => h) setup.options.toOptions }
  let snap ← Language.Lean.process head none { ctx with }
  let some st := Language.Lean.waitForFinalCmdState? snap | IO.Process.exit 3
  writeModule st.env (get "-o")
  if get "-i" != "" then
    let i : Lean.Server.Ilean := { module := setup.name, directImports := #[], references := {}, decls := {} }
    IO.FS.writeFile (get "-i") (Json.compress (toJson i))
  if get "-c" != "" then
    let c ← try
        let ctx := { fileName := file, fileMap := ctx.fileMap, options := st.scopes[0]!.opts : Core.Context }
        Prod.fst <$> (Compiler.LCNF.emitC setup.name).toIO ctx { env := st.env }
      catch _ => pure ""
    IO.FS.writeFile (get "-c") c
