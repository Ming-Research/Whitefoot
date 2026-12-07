import Lean.Data.Json
import WhitefootProof.Parser
import Fixtures.OldFragment
import Fixtures.Types

/-!
`lake exe runs`, run from this directory, runs the machine of the model of
`spec/next/` (the library `Whitefoot`) on the conformance cases of the older
model's fragment (`fragment-cases.txt`), through the provisional rows of
`Fixtures/OldFragment.lean`. Each `run` case must end its execution with its
expected exit status, and each `accept` case must reach no stuck stop within
the step budget. The other cases are not run: a `reject` case has no
execution.

It then compares the probes of part L3 (`Fixtures/Types.lean`) with their
cases' verdicts: a probe that accepts matches a case of kind `accept` or
`run`; a probe that rejects matches a case of kind `reject`, with the same
rule where the probe compares it, and with the repair part the case's doc
names. Each case a probe or the list of cases not probed names must be in the
manifest.
-/

open Kernel

/-- The steps a case may take, as the older model's comparison allows. -/
def budget : Nat := 10000000

def ofChars (cs : List Char) : String :=
  cs.foldl String.push ""

def stopText : Stop → String
  | .waits _ => "waits"
  | .exhausted => "exhausted"
  | .ended => "ended"
  | .stuck why => s!"stuck: {why}"

def describe : Outcome Fixture.Pt → String
  | .ended _ _ => "ended with a value that reports no exit status"
  | .stopped ss _ => "stopped, " ++ ", ".intercalate (ss.map fun (s, x) => s!"strand {s} {stopText x}")
  | .outOfFuel _ => s!"took {budget} steps without ending"

/-- The problems of one probe against its case's expected verdict. -/
def probeProblems (p : TypeProbe.Probe) (expect : Lean.Json) : Array String :=
  let kind := (expect.getObjValAs? String "kind").toOption.getD ""
  let rule := (expect.getObjValAs? String "rule").toOption.getD ""
  match p.verdict with
  | .accept =>
    if kind == "accept" || kind == "run" then #[]
    else #[s!"{p.id}: the model accepts, the case's verdict is {kind} {rule}"]
  | .outside why => #[s!"{p.id}: the model gives no verdict: {why}"]
  | .reject r _ site _ _ =>
    if kind != "reject" then #[s!"{p.id}: the model rejects by {r} at {site}, the case's verdict is {kind}"]
    else if p.compareRule && r != rule then
      #[s!"{p.id}: the model rejects by {r}, the case by {rule}"]
    else if !p.repairAgrees then
      #[s!"{p.id}: the model's repair names another part than the case's doc"]
    else #[]

def main : IO UInt32 := do
  let manifest ← IO.FS.readFile "../tests/conformance/manifest.jsonl"
  let listed := (← IO.FS.readFile "fragment-cases.txt").splitOn "\n"
    |>.map (fun l => ofChars (l.toList.filter (!·.isWhitespace)))
    |>.filter fun l => !l.isEmpty && !l.startsWith "#"
  let mut problems : Array String := #[]
  let mut runCases := 0
  let mut ran := 0
  let mut acceptCases := 0
  let mut accepted := 0
  let mut expects : Array (String × Lean.Json) := #[]
  for line in manifest.splitOn "\n" do
    if line.toList.all Char.isWhitespace || line.startsWith "#" then continue
    let json ← match Lean.Json.parse line with
      | .ok j => pure j
      | .error e => throw (IO.userError s!"a manifest line is not JSON: {e}")
    let some id := (json.getObjValAs? String "id").toOption | continue
    let some expect := (json.getObjVal? "expect").toOption | continue
    expects := expects.push (id, expect)
    unless listed.contains id do continue
    let some kind := (expect.getObjValAs? String "kind").toOption | continue
    unless kind == "run" || kind == "accept" do continue
    let src ← IO.FS.readFile s!"../tests/conformance/cases/{id}.wf"
    match Whitefoot.parseProgram src with
    | .error _ => problems := problems.push s!"{id} ({kind}): the older model's parser does not read it"
    | .ok p =>
      let o := Kernel.run (Fixture.Prog.mk p) {} budget false
      if kind == "run" then
        runCases := runCases + 1
        let expected := (expect.getObjValAs? Int "exit").toOption.getD 0
        match o with
        | .ended h _ =>
          match Fixture.statusOf h with
          | some code =>
            if code == expected then ran := ran + 1
            else problems := problems.push s!"{id} (run): exit status {code}, expected {expected}"
          | none => problems := problems.push s!"{id} (run): {describe o}, expected exit {expected}"
        | _ => problems := problems.push s!"{id} (run): {describe o}, expected exit {expected}"
      else
        acceptCases := acceptCases + 1
        match o with
        | .stopped ss _ =>
          if ss.any (fun (_, x) => match x with | .stuck _ => true | _ => false) then
            problems := problems.push s!"{id} (accept): {describe o}"
          else accepted := accepted + 1
        | _ => accepted := accepted + 1
  IO.println (s!"runs: {ran} of {runCases} run cases end with their expected exit status; " ++
    s!"{accepted} of {acceptCases} accept cases reach no stuck stop")
  let mut agreed := 0
  for p in TypeProbe.probes do
    match expects.find? (·.1 == p.id) with
    | none => problems := problems.push s!"{p.id}: a probe names a case the manifest does not have"
    | some (_, expect) =>
      let found := probeProblems p expect
      if found.isEmpty then agreed := agreed + 1
      problems := problems ++ found
  for (id, _) in TypeProbe.notProbed do
    unless expects.any (·.1 == id) do
      problems := problems.push s!"{id}: a case listed as not probed is not in the manifest"
  IO.println (s!"probes: {agreed} of {TypeProbe.probes.length} probes of part L3 agree with their " ++
    s!"cases; {TypeProbe.notProbed.length} cases are listed as not probed")
  if problems.isEmpty then
    return 0
  for p in problems do
    IO.eprintln p
  IO.eprintln s!"runs: {problems.size} problems"
  return 1
