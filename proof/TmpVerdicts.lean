import Cases
import Fixtures.ProgramCalls

open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def has (s t : String) : Bool := (s.splitOn t).length > 1

def main (args : List String) : IO UInt32 := do
  let [k, n] := args.filterMap String.toNat? | return 2
  let .ok cases ← Conformance.load | return 3
  let out ← IO.getStdout
  let mut i := 0
  for c in cases do
    unless c.source.endsWith ".wf" do continue
    let text ← IO.FS.readFile s!"../{c.source}"
    unless has text "&" && (["requires", "ensures", "invariant", ".pages"].any (has text)) do continue
    i := i + 1
    unless i % n == k do continue
    let start ← IO.monoMsNow
    out.putStr s!"VERDICT {c.id}\t{c.kind}\t"
    out.flush
    let v := match callVerdicts (bundle text) with
      | none => "unread"
      | some [] => "ok"
      | some vs => "|".intercalate vs
    out.putStr s!"{v.replace "\n" " "}"
    out.putStrLn s!"\t{(← IO.monoMsNow) - start}"
    out.flush
  out.putStrLn s!"END {i} cases chosen"
  return 0
