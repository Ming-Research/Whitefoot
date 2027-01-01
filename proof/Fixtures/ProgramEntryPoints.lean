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

end ProgramReader

namespace ProgramReader
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures
open Kernel.Modules.Reader (stdDir)

/-- Keep the graph and private unit main of the selection regression.
Supply the standard host records required by the executable reader. -/
def processGraph : SourceProgram :=
  let faces := ["time", "io", "text", "fs", "net", "process"].filterMap fun n =>
    (hostInterface [n]).map fun face =>
      ((stdDir ++ [n], "module.wfm"), RecordKind.source, bytesOf face.1)
  let graph := "pkg::time: [];\npkg::io: [pkg::time];\npkg::text: [];\npkg::fs: [pkg::io, pkg::text];\npkg::net: [pkg::io, pkg::time];\npkg::process: [pkg::io, pkg::text, pkg::fs, pkg::time];\n"
  let records := privateGraph.records.filter (fun recd => recd.1.1 == []) ++
    ((stdDir, "modules.wfg"), RecordKind.graph, bytesOf graph) :: faces
  { privateGraph with records, host := { dirs := [] :: stdDir :: faces.map (·.1.1), files := records.map Prod.fst } }

def processPoint (name : String) :=
  let choice := (selecting name).entry
  let p := processGraph
  let a := programReader p choice 64
  let r := project (inputs p choice 64) p
  let pt : SourcePt := Code.entry (a.code p)
  (checksPass a p, r.mapping.name 0, pt.fn, r.code.nodeOf r.calls.points.bodies pt, (a.layout p).site pt)

#guard processGraph.binds
#guard hostRecords processGraph
#guard processGraph.records.all record

#eval show IO Unit from do
  for name in ["first", "second", "third"] do
    let actual := processPoint name
    unless actual == (true, "main", "main", some (0, 0), some ("main", 0)) do
      let g := inputs processGraph (selecting name).entry 64
      let a := reader g stdDir
      let unread := match readParallel g processGraph with
        | .error es => reprStr (es.map ReadBodies.UnreadForm.form)
        | .ok r => reprStr (r.unread.map ReadRecords.Unread.form)
      let verdict := match moduleVerdict a processGraph with
        | .accept => "accepted"
        | .reject e => e.rule
        | .input why => why
        | .unfinished => "unfinished"
      throw <| IO.userError s!"{name} {reprStr actual}, modules {verdict}, readable {a.readable processGraph}, unread {unread}"
#guard match moduleVerdict (programReader processGraph (selecting "main").entry 64) processGraph with
  | .reject r => r.rule == "PROG-3" && r.site.file == Modules.Fixtures.Forms.mainFile
  | _ => false

end ProgramReader
