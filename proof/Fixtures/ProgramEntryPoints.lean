import Fixtures.ProgramReaderDefs

namespace ProgramReader
open Kernel Kernel.ReadProgram ParallelLaws

def entryIndex (p : SourceProgram) (choice : Option Modules.DeclRef) :=
  let a := programReader p choice 64
  let r := project (inputs p choice 64) p
  let pt : SourcePt := Code.entry (a.code p)
  (functionChecks a p,r.mapping.name 0,pt.fn,r.code.nodeOf r.calls.points.bodies pt,
    (a.layout p).site pt)

#guard ([loneReturn,echo,ParallelVariants.indexed].map (entryIndex · none) ++
  ["first","second","third"].map fun x => entryIndex graphProgram (some (.decl ⟨[],[]⟩ x))).all
    (· == (true, "main", "main", some (0, 0), some ("main", 0)))

-- The check must fail once the first body is not the entry's.
#guard let r := project (inputs echo none 64) echo
  r.entryRead &&
    !{ r with calls.points.bodies.parts := ("", none) :: r.calls.points.bodies.parts }.entryRead

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
open Kernel.Modules.Reader (stdDir)

/-- Keep the graph and private unit main of the selection regression.
Supply the standard host records required by the executable reader. -/
def withHosts (source : SourceProgram) : SourceProgram :=
  let faces := ["time", "io", "text", "fs", "net", "process"].filterMap fun n =>
    (hostInterface [n]).map fun face =>
      ((stdDir ++ [n], "module.wfm"), RecordKind.source, bytesOf face.1)
  let graph := "pkg::time: [];\npkg::io: [pkg::time];\npkg::text: [];\npkg::fs: [pkg::io, pkg::text];\npkg::net: [pkg::io, pkg::time];\npkg::process: [pkg::io, pkg::text, pkg::fs, pkg::time];\n"
  let records := source.records.filter (fun recd => recd.1.1 == []) ++
    ((stdDir, "modules.wfg"), RecordKind.graph, bytesOf graph) :: faces
  { source with records, host := { dirs := [] :: stdDir :: faces.map (·.1.1), files := records.map Prod.fst } }

def processGraph : SourceProgram := withHosts privateGraph

/-- The other invocation form. The invocation value holds open directories,
so a private entry that takes it must close them [PROV-6]. -/
def inputsGraph (close : Bool := true) : SourceProgram :=
  let source := entryGraph "std::process::ExitStatus" ("\nfn main(inputs: std::process::Inputs)" ++
    if close then " -> status: std::process::ExitStatus pure waits {\n" ++
      "  let std::process::Inputs(cwd: cwd_directory, handles: handles, ..) = move inputs;\n" ++
      "  let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;\n" ++
      "  std::fs::close_directory(factory: &handles, directory: move cwd);\n" ++
      "  std::fs::close_directory_write(factory: &handles, directory: move cwd_write);\n" ++
      "  return std::process::exit_status(code: 0_u8);\n}\n"
    else Process.statusBody)
  let graph := "pkg: [std::fs, std::process];\n\nentry one = pkg::first;\n\nentry two = pkg::second;\n"
  withHosts { source with records := source.records.map fun r =>
    if r.1 == ([], "modules.wfg") then (r.1, .graph, bytesOf graph) else r }

def processPoint (name : String) (p : SourceProgram := processGraph) :=
  let choice := (selecting name).entry
  let a := programReader p choice 64
  let r := project (inputs p choice 64) p
  let pt : SourcePt := Code.entry (a.code p)
  (checksPass a p, r.mapping.name 0, pt.fn, r.code.nodeOf r.calls.points.bodies pt, (a.layout p).site pt)

#guard processGraph.binds
#guard hostRecords processGraph
#guard processGraph.records.all record

-- Check the selected body as well as its internal name and first point.
#guard [("first", none), ("second", some "2_u8"), ("third", some "3_u8")].all fun (name, code) =>
  let g := inputs processGraph (selecting name).entry 64
  processPoint name == (true, "main", "main", some (0, 0), some ("main", 0)) &&
    mainText g processGraph == some (expectedMain code)

#guard hostRecords inputsGraph && inputsGraph.binds && inputsGraph.records.all record
#guard processPoint "main" inputsGraph == (true, "main", "main", some (0, 0), some ("main", 0))
-- Omitting the closes leaves the signature and the point, and acceptance fails.
#guard processPoint "main" (inputsGraph false) == (false, "main", "main", some (0, 0), some ("main", 0))

#guard moduleVerdict { programReader processGraph (selecting "main").entry 64 with selectedEntry := none }
  processGraph == .accept
#guard match moduleVerdict (programReader processGraph (selecting "main").entry 64) processGraph with
  | .reject r => r.rule == "PROG-3" && r.site.file == Modules.Fixtures.Forms.mainFile
  | _ => false

end ProgramReader
