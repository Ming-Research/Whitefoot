import Fixtures.ProgramReaderDefs

namespace ProgramReader
open Kernel Kernel.ReadProgram ParallelLaws

def entryIndex (p : SourceProgram) (choice : Option Modules.DeclRef) :=
  let a := programReader p choice 64
  let r := project (inputs p choice 64) p
  let pt : SourcePt := Code.entry (a.code p)
  (checksPass a p,r.mapping.name 0,pt.fn,r.code.nodeOf r.calls.points.bodies pt,
    (a.layout p).site pt)

#guard ([loneReturn,echo,ParallelVariants.indexed].map (entryIndex · none) ++
  ["first","second","third"].map fun x => entryIndex graphProgram (some (.decl ⟨[],[]⟩ x))).all
    (· == (true, "main", "main", some (0, 0), some ("main", 0)))

end ProgramReader
