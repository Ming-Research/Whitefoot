import Lean.Data.Json
import Fixtures.Provisional

/-!
`lake exe runs`, run from this directory, runs the machine of the model of
`spec/next/` (the library `Whitefoot`) on the conformance cases of the older
model's fragment (`fragment-cases.txt`). Each case's source passes the
syntactic stages of part L2 (`judgeRecord`), its derivation tree is read as
a source (`readSource`), and the machine executes the construct table's rows
(`Rows.lean`) under the provisional parameters of `Fixtures/Provisional.lean`.
Each `run` case must end its execution with its expected exit status, and
each `accept` case must reach no stuck stop within the step budget. The other
cases are not run: a `reject` case has no execution.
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

def describe : Outcome SourcePt → String
  | .ended _ _ => "ended with a value that reports no exit status"
  | .stopped ss _ => "stopped, " ++ ", ".intercalate (ss.map fun (s, x) => s!"strand {s} {stopText x}")
  | .outOfFuel _ => s!"took {budget} steps without ending"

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
  let mut times : Array (String × Nat) := #[]
  for line in manifest.splitOn "\n" do
    if line.toList.all Char.isWhitespace || line.startsWith "#" then continue
    let json ← match Lean.Json.parse line with
      | .ok j => pure j
      | .error e => throw (IO.userError s!"a manifest line is not JSON: {e}")
    let some id := (json.getObjValAs? String "id").toOption | continue
    unless listed.contains id do continue
    let some expect := (json.getObjVal? "expect").toOption | continue
    let some kind := (expect.getObjValAs? String "kind").toOption | continue
    unless kind == "run" || kind == "accept" do continue
    let bytes := (← IO.FS.readBinFile s!"../tests/conformance/cases/{id}.wf").toList.map (·.toNat)
    match judgeRecord .source bytes with
    | .derived tree _ =>
      let started ← IO.monoMsNow
      let o := Kernel.run (Fixture.codeOf (readSource tree)) {} budget false
      let kept := match o with
        | .ended _ _ => "ended"
        | .stopped _ _ => "stopped"
        | .outOfFuel _ => "out of steps"
      times := times.push (s!"{id} ({kept})", (← IO.monoMsNow) - started)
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
    | _ => problems := problems.push s!"{id} ({kind}): the syntactic stages reject it"
  IO.println (s!"runs: {ran} of {runCases} run cases end with their expected exit status; " ++
    s!"{accepted} of {acceptCases} accept cases reach no stuck stop")
  let slowest := (times.qsort fun a b => a.2 > b.2).toList.take 5
  IO.println ("runs: the slowest cases: " ++ ", ".intercalate (slowest.map fun (c, ms) => s!"{c} {ms} ms"))
  if problems.isEmpty then
    return 0
  for p in problems do
    IO.eprintln p
  IO.eprintln s!"runs: {problems.size} problems"
  return 1
