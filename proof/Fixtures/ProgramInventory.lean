import Whitefoot.ChapterSettingProof.Parts
import Fixtures.ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram
open Kernel.Modules.Fixtures.Forms (inputOf)

/-- Only the physical directory changes. The graph and both records
have identical contents. -/
def rooted (root : String) : SourceProgram :=
  inputOf (.graph [root]) [[root]]
    [(([root],"modules.wfg"),"pkg: [];\n\nentry main = pkg::run;\n"),
     (([root],"module.wfm"),"public fn run() -> result: u64 pure doc \"Runs.\";\n"),
     (([root],"main.wf"),"const size: u64 = 3_u64;\n\nfn run() -> result: u64 pure {\n  return size;\n}\n")]

def rootedChecks (root : String) :=
  let p := rooted root
  let g := inputs p (some (.decl ⟨[root],[]⟩ "run")) 64
  let a := reader g p.stdRoot
  let r := project g p
  (a.readable p, checksPass a p, r.built.constantNames.map fun x =>
    ((r.input.chapterSetting.constant x).isSome,x.toList.any [' ', '#', '?', '^', '&'].contains))

#guard rootedChecks "dir" == (true,true,[(true,false)])
#guard ["my dir","x#","x?","x^","x&"].all fun root =>
  rootedChecks root == (true,true,[(true,true)])

theorem pathConflict {I : ChapterInput} {x : String}
    (found : (I.chapterSetting.constant x).isSome = true)
    (bad : x.toList.any [' ', '#', '?', '^', '&'].contains = true) : ¬ I.Lawful := by
  obtain ⟨c,mem,forbidden⟩ := List.any_eq_true.mp bad
  exact fun laws => laws.constNames x found c mem (by simpa using forbidden)

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram
open Kernel.Modules.Fixtures.Forms (inputOf)

def unlinked (named : Bool) : SourceProgram :=
  inputOf (.graph []) [[], ["a"]]
    [(([], "modules.wfg"), "pkg::a: [];\npkg: [pkg::a];\n" ++
        (if named then "\nentry main = pkg::run;\n" else "")),
     (([], "module.wfm"), "public fn run() -> result: u64 pure doc \"Runs.\";\n"),
     (([], "main.wf"), "fn run() -> result: u64 pure {\n  let x = pkg::a::probe();\n  return x;\n}\n"),
     ((["a"], "module.wfm"), "public fn probe() -> result: u64 pure doc \"Asks.\";\n")]

def linkTest (p : SourceProgram) :=
  let a := programReader p (some (.decl ⟨[], []⟩ "run")) 64
  (frontChecks p,byName p "run",(a.functions p).map fun f => (f.host,(a.declaration p f.name).isSome))

#guard [false,true].map (linkTest ∘ unlinked) ==
  [((true,[true,true,true,true],true),(false,false,some 2),[(false,false),(true,true)]),
   ((true,[true,true,true,true],false),(true,false,some 2),[(false,false),(true,true)])]

def linked : SourceProgram :=
  inputOf (.graph []) [[], ["a"]]
    [(([], "modules.wfg"), "pkg::a: [];\npkg: [pkg::a];\n"),
     (([], "module.wfm"), "public fn run() -> result: u64 pure doc \"Runs.\";\n"),
     (([], "main.wf"), "fn run() -> result: u64 pure {\n  let x = pkg::a::probe();\n  return x;\n}\n"),
     ((["a"], "module.wfm"), "public fn probe() -> result: u64 pure doc \"Asks.\";\n"),
     ((["a"], "a.wf"), "fn probe() -> result: u64 pure {\n  return 1_u64;\n}\n")]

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
