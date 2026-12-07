import Lean.Data.Json
import WhitefootProof.Parser
import Fixtures.OldFragment
import Fixtures.ConcurrencyCases

/-!
`lake exe runs`, run from this directory, runs the machine of the model of
`spec/next/` (the library `Whitefoot`) on the conformance cases of the older
model's fragment (`fragment-cases.txt`), through the provisional rows of
`Fixtures/OldFragment.lean`. Each `run` case must end its execution with its
expected exit status, and each `accept` case must reach no stuck stop within
the step budget. The other cases are not run: a `reject` case has no
execution.

It then checks the transcribed cases of chapter 12
(`Fixtures/ConcurrencyCases.lean`) against the verdict table of the
redesigned language: the manifest with the verdict ledger of
`tests/conformance/next/ledger/` laid over it (`spec/next/README.md`, "The
overlay"), a case the redesign adds being the ledger's alone. Each record's
case must be in the table with the record's kind;
the model's verdict must be that kind, a reject's rejection naming the
record's rule and a run's script reaching the case's exit; and a reject's
rule must be the table's, mapped through `spec/next/rules/*.tsv` when the
manifest states it.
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

/-- The destinations of an id of the active specification in the rule map:
the `new` id of each of its rows that does not retire, a `keep` row's being
the id itself (`spec/next/README.md`, "A case's rules"). -/
def destinations (rows : List (List String)) (old : String) : List String :=
  (rows.filterMap fun cols =>
    match cols with
    | o :: _ :: d :: n :: _ => if o == old && d != "retire" then some (if d == "keep" then o else n) else none
    | _ => none).eraseDups

/-- The JSON objects of a file of JSON lines, `#` lines and blank lines left
out. -/
def jsonLines (text : String) : IO (List Lean.Json) := do
  let mut out : List Lean.Json := []
  for line in text.splitOn "\n" do
    if line.toList.all Char.isWhitespace || line.startsWith "#" then continue
    match Lean.Json.parse line with
    | .ok j => out := out ++ [j]
    | .error e => throw (IO.userError s!"a line is not JSON: {e}")
  return out

/-- The problem of one transcribed case of chapter 12 against its entry of
the verdict table, if any: `expect` is that entry, and `mapped` says it is the
manifest's, whose rule maps through `rows`. -/
def caseProblem (rows : List (List String)) (c : Probe.Cases.Case) (expect : Lean.Json) (mapped : Bool) :
    Option String :=
  let kind := (expect.getObjValAs? String "kind").toOption.getD ""
  let expected : Option Probe.Cases.Kind := match kind with
    | "accept" => some .accept
    | "reject" => some .reject
    | "run" => some .run
    | _ => none
  if expected != some c.kind then
    some s!"the verdict table's kind is {kind}, the record's {reprStr c.kind}"
  else
    match c.kind, c.verdict with
    | .reject, .reject r =>
      let rule := (expect.getObjValAs? String "rule").toOption.getD ""
      let rules := if mapped then destinations rows rule else [rule]
      if r.rule != c.rule then some s!"the model rejects with {r.rule}, the record says {c.rule}"
      else if !rules.contains c.rule then
        some s!"the verdict table's rule {rule} maps to {rules}, not {c.rule}"
      else none
    | .accept, .accept => none
    | .run, .exit code =>
      let exit := (expect.getObjValAs? Int "exit").toOption.getD 0
      if code != some exit then some s!"the run ends with {code}, the verdict table's exit is {exit}"
      else none
    | _, .reject r => some s!"the model rejects with {r.rule} at {r.location}: {r.payload}"
    | _, _ => some s!"the model's verdict is not a {kind}"

/-- The problems of the transcribed cases of chapter 12, each a line. -/
def checkCases (manifest ledger : List Lean.Json) (rows : List (List String)) : Array String :=
  let idOf := fun (j : Lean.Json) => (j.getObjValAs? String "id").toOption
  Probe.Cases.all.toArray.filterMap fun c =>
    let place := s!"{c.id} (Fixtures/ConcurrencyCases.lean)"
    let over := ledger.find? (idOf · == some c.id)
    let problem : Option String :=
      match manifest.find? (idOf · == some c.id) with
      | none =>
        -- A case the redesign adds is the ledger's alone.
        match over.bind fun j => (j.getObjVal? "target").toOption with
        | some t => caseProblem rows c t false
        | none => some "no case of the manifest or of the verdict ledger has this id"
      | some entry =>
        if (over.bind fun j => (j.getObjValAs? Bool "removed").toOption) == some true then
          some "the verdict ledger removes this case"
        else
          match over.bind fun j => (j.getObjVal? "target").toOption with
          | some t => caseProblem rows c t false
          | none => caseProblem rows c ((entry.getObjVal? "expect").toOption.getD .null) true
    problem.map fun p => s!"{place}: {p}"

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
  let manifestJson ← jsonLines manifest
  let mut ledger : List Lean.Json := []
  for e in (← System.FilePath.readDir "../tests/conformance/next/ledger") do
    if e.path.extension == some "jsonl" then
      ledger := ledger ++ (← jsonLines (← IO.FS.readFile e.path))
  let mut rows : List (List String) := []
  for e in (← System.FilePath.readDir "../spec/next/rules") do
    if e.path.extension == some "tsv" then
      rows := rows ++ ((← IO.FS.readFile e.path).splitOn "\n").map (·.splitOn "\t")
  let caseProblems := checkCases manifestJson ledger rows
  IO.println s!"runs: {Probe.Cases.all.length - caseProblems.size} of {Probe.Cases.all.length} transcribed cases of chapter 12 agree with the verdict table"
  problems := problems ++ caseProblems
  if problems.isEmpty then
    return 0
  for p in problems do
    IO.eprintln p
  IO.eprintln s!"runs: {problems.size} problems"
  return 1
