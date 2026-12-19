import Lake.CLI.Main
import Lake.Config.InstallPath
import Lake.DSL
import Lake.Load.Package
import Lean.Compiler.NameMangling
import Lean.Util.Path

open Lean System

private def isModuleName : Name → Bool
  | .str parent part =>
    !part.isEmpty && part != "." && part != ".." && !(FilePath.mk part).isAbsolute &&
      !(part.any fun c => c == Char.ofNat 0 || FilePath.pathSeparators.contains c) &&
      (parent.isAnonymous || isModuleName parent)
  | _ => false

-- Read mangled file stems from stdin. The Lake package configuration gives the
-- prefix. Tag the JSON result so the caller can relay Lean's diagnostics.
def main : IO Unit := do
  let input ← IO.getStdin
  let stems ← input.lines

  let (elanInstall?, leanInstall?, lakeInstall?) ← Lake.findInstall?
  let options : Lake.LakeOptions := { elanInstall?, leanInstall?, lakeInstall? }
  let config ← match ← options.mkLoadConfig.toBaseIO with
    | .ok config => pure config
    | .error err => throw (IO.userError err.toString)
  let some pkg ← (Lake.loadPackage config).toBaseIO
    | throw (IO.userError "could not load the proof package configuration")
  let packageStem := mkModuleInitializationStem .anonymous pkg.id?
  let mut sources := #[]
  for stem in stems do
    if let some moduleStem := stem.dropPrefix? packageStem then
      if let some name := Name.demangle? moduleStem.copy then
        if isModuleName name then
          let source := modToFilePath "." name "lean"
          sources := sources.push (stem, source.toString)
  IO.println s!"modules {(toJson sources).compress}"
