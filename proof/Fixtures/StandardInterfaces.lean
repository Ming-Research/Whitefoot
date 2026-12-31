import Whitefoot.ReadProgram.StandardInterfaces

open Kernel.ReadProgram

/-- The row of the library's graph for a module and its dependencies. -/
private def row (n : String) (deps : List String) : String :=
  "pkg::" ++ n ++ ": [" ++ ", ".intercalate (deps.map ("pkg::" ++ ·)) ++ "];"

private def listed (n : String) (deps : List String) : Bool :=
  ((include_str "../../lib/std/modules.wfg").splitOn "\n").contains (row n deps)

#guard ["time","io","text","fs","net","process"].all fun n =>
  match hostInterface [n] with
  | some (face,deps) => !face.isEmpty && listed n deps
  | none => false
#guard !listed "io" []
