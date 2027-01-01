import Cases
import Fixtures.ProgramCalls
import Fixtures.GraphReader

open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

namespace Kernel.Modules

def verdictInput (c : Conformance.Case) : IO SourceProgram := do
  let path : System.FilePath := "../" ++ c.source
  let single := c.source.endsWith ".wf"
  let host : Host ← if single then pure { dirs := [[]], files := [([], "main.wf")] } else Reader.readTree path []
  let mut records := []
  for f in host.files do
    unless f.2.endsWith ".wf" || f.2 == "module.wfm" || f.2 == "modules.wfg" do continue
    let k := if f.2 == "modules.wfg" then RecordKind.graph else .source
    let bs ← Reader.readBytes (if single then path else Reader.hostPath path [] f)
    records := records ++ [(f, k, bs)]
  let std := processBundle ""
  let files := host.files ++ std.host.files.drop 1
  let dirs := host.dirs ++ std.host.dirs.drop 1
  return {
    host := { dirs, files }
    records := records ++ std.records.drop 1
    stdRoot := std.stdRoot
    main := if single then .bundle host.files else .graph [] }

end Kernel.Modules

def main (args : List String) : IO UInt32 := do
  let [k, n] := args.filterMap String.toNat? | return 2
  let .ok cases ← Conformance.load | return 3
  for (c, i) in cases.zipIdx do
    unless i % n == k do continue
    let src ← Kernel.Modules.verdictInput c
    let v := if !(unreadData given src).isEmpty then "unread-source" else
      match callVerdicts src with
      | none => "unread-body"
      | some [] => "ok"
      | some vs => "|".intercalate vs
    IO.println s!"{c.id}\t{c.kind}\t{v.replace "\n" " "}"
  return 0
