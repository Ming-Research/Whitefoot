import Fixtures.ProgramInventoryDefs

namespace ProgramReader
open Kernel Kernel.ReadProgram
open Kernel.Modules.Fixtures.Forms (inputOf)

#guard rootedChecks "dir" == (true,true,[(true,false)])
#guard ["my dir","x#","x?","x^","x&","x~1","x~~","x#~ ?^&"].all fun root =>
  rootedChecks root == (true,true,[(true,false)])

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

namespace ProgramReader
open Kernel Kernel.ReadProgram
open Kernel.Modules.Fixtures.Forms (inputOf)

def rootedParameter (root : String) : SourceProgram :=
  inputOf (.graph [root]) [[root]]
    [(([root],"modules.wfg"),"pkg: [];\n\nentry main = pkg::run;\n"),
     (([root],"module.wfm"),"public fn run() -> result: u64 pure doc \"Runs.\";\n"),
     (([root],"main.wf"),"fn f<const n: u64>() -> result: u64 pure contract {\n  ensures result == n;\n} {\n  return n;\n}\n\nfn run() -> result: u64 pure {\n  let x = f::<3>();\n  return x;\n}\n")]

def nameRun (root : String) (p : SourceProgram) :=
  let g := inputs p (some (.decl ⟨[root],[]⟩ "run")) 64
  let r := project g p
  (functionChecks (reader g p.stdRoot) p, r.built.constantNames.map (fun x => (r.input.consts x).isSome),
    match Kernel.runFrom r.code {} 500 (startWith r.code {}) with
    | .ended [.owned (.int _ _ n)] _ => toString n
    | .ended .. => "other"
    | .stopped ss _ => s!"stopped {reprStr ss}"
    | .outOfFuel _ => "fuel")

#guard ["dir","x#~ ?^&"].all fun root => nameRun root (rooted root) == (true,[true],"3")


#guard ["dir","x#~ ?^&","x$"].all fun root => nameRun root (rootedParameter root) == (true,[true],"3")

end ProgramReader
