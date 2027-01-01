import Fixtures.ProgramInventoryDefs

namespace ProgramReader
open Kernel Kernel.ReadProgram
open Kernel.Modules.Fixtures.Forms (inputOf)

#guard rootedChecks "dir" == (true,true,[(true,false)])
#guard ["my dir","x#","x?","x^","x&"].all fun root =>
  rootedChecks root == (true,true,[(true,true)])

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram
open Kernel.Modules.Fixtures.Forms (inputOf)

#guard [false,true].map (linkTest ∘ unlinked) ==
  [((true,[true,true,true,true],true),(false,false,some 2),[(false,false),(true,true)]),
   ((true,[true,true,true,true],false),(true,false,some 2),[(false,false),(true,true)])]
#guard byName linked "run" == (true,true,some 2)

end ProgramReader

namespace ProgramReader
open Kernel

#guard Prelude.functions.all fun f =>
  let xs := f.header.params.map (·.name)
  decide xs.Nodup && xs.all fun x =>
    (referentBinding x).isNone && !declaredInBody x && !isEntryName x && !machineName x
#guard Prelude.functions.all fun f =>
  f.name != "shared_close" || f.header.params.all (·.kind != "&")

end ProgramReader
