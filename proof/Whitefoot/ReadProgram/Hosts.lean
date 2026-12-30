import Whitefoot.ReadProgram.Source
namespace Kernel.ReadProgram

/-- PRE-2 identifies the supplied modules by their path in the standard
library. Its six interfaces are the records checked against appendix B. -/
def hostInterface : List String → Option (String × List String)
  | ["time"] => some (include_str "../../../lib/std/time/module.wfm", [])
  | ["io"] => some (include_str "../../../lib/std/io/module.wfm", ["time"])
  | ["text"] => some (include_str "../../../lib/std/text/module.wfm", [])
  | ["fs"] => some (include_str "../../../lib/std/fs/module.wfm", ["io","text"])
  | ["net"] => some (include_str "../../../lib/std/net/module.wfm", ["io","time"])
  | ["process"] => some (include_str "../../../lib/std/process/module.wfm", ["io","text","fs","time"])
  | _ => none

def suppliedByBuild (std : Modules.DirId) : Modules.DeclRef → Bool
  | .decl m _ => m.pkg == std && (hostInterface m.path).isSome
  | _ => false

def hostRecord (p : SourceProgram) (raw : Modules.Program) (m : Modules.ModId) : Bool :=
  if m.pkg != p.stdRoot then true else
  match hostInterface m.path with
  | none => true
  | some (face,deps) =>
    raw.deps m == deps.map (fun n => ⟨p.stdRoot,[n]⟩) &&
    raw.recordsOf m == [m.interfaceFile] &&
    (p.records.filter (·.1 == m.interfaceFile)).map (·.2.2) == [bytesOf face]

def hostRecords (p : SourceProgram) : Bool :=
  let raw := ReadRecords.readProgram p
  match Modules.boundUnit raw with
  | .ok u => u.modules.all (hostRecord p raw)
  | _ => true

end Kernel.ReadProgram
