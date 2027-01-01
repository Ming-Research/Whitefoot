import Fixtures.HostCases

/-!
`lake exe runs` with an argument, run from this directory, runs the machine of
the model on the `run` cases of the manifest with the native host that
`host.mk` builds.

* `--list` prints the identities of those cases.
* `--host HOST ID...` runs the named cases and prints one result a line.
* `--results FILE` checks that a file holds exactly one result for each case
  and that every case passed.
-/

namespace RunChecks.HostRuns

open Kernel Kernel.HostReplay

private def runCases : IO (List Conformance.Case) := do
  return (← IO.ofExcept (← Conformance.load)).filter (·.kind == "run")

private def field (j : Lean.Json) (name : String) : IO String :=
  IO.ofExcept (j.getObjValAs? String name)

private def results (file : String) : IO UInt32 := do
  let lines := (← IO.FS.lines file).filter (!·.isEmpty)
  let rows ← lines.toList.mapM fun line => do
    let j ← IO.ofExcept (Lean.Json.parse line)
    return (← field j "id", ← field j "result")
  let mut totals : List (String × Nat) := []
  for (_, kind) in rows do
    let n := (totals.lookup kind).getD 0
    totals := (kind, n + 1) :: totals.filter (·.1 != kind)
  for (kind, n) in totals do IO.println s!"{kind}: {n}"
  let covered := coverage (← runCases) (rows.map Prod.fst)
  if let .error why := covered then IO.eprintln why
  return if covered.toBool && rows.all (·.2 == "passed") then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--list"] =>
    for c in ← runCases do IO.println c.id
    return 0
  | ["--results", file] => results file
  | "--host" :: host :: ids =>
    let cases ← runCases
    let library ← CaseSources.standard "../lib/std"
    let mut failed := ids.isEmpty
    for id in ids do
      let some c := cases.find? (·.id == id) | throw (IO.userError s!"no run case {id}")
      let seen ← Cases.observe host library c.id c.source (c.arrange.getD {}) 1000000
      let result := Cases.compare c seen
      failed := failed || result.failure.isSome
      IO.println result.json.compress
      (← IO.getStdout).flush
    return if failed then 1 else 0
  | _ => throw (IO.userError "expected --list, --results FILE or --host HOST ID...")

end RunChecks.HostRuns
