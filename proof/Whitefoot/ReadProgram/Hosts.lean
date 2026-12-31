module

public import Whitefoot.ReadProgram.StandardInterfaces
public import Whitefoot.ReadProgram.Source

@[expose] public section

namespace Kernel.ReadProgram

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
