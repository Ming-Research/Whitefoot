import Lean.Data.Json
import WhitefootProof.Parser
import Fixtures.OldFragment
import Fixtures.OwnershipCases

/-!
`lake exe runs`, run from this directory, runs the machine of the model of
`spec/next/` (the library `Whitefoot`) on the conformance cases of the older
model's fragment (`fragment-cases.txt`), through the provisional rows of
`Fixtures/OldFragment.lean`. Each `run` case must end its execution with its
expected exit status, and each `accept` case must reach no stuck stop within
the step budget. The other cases are not run: a `reject` case has no
execution.

It then checks the record of each conformance case transcribed for part L4
(`Fixtures/OwnershipCases.lean`) against the verdict the draft gives that
case: the target of its entry in the verdict ledger
(`tests/conformance/next/ledger/`), or else the manifest's verdict with its
cited rule routed through the draft's rule maps (`spec/next/rules/`). A
record must cite the rules its manifest case cites, have the verdict's kind,
a `run` case counting as `accept`, and, for a rejection, the verdict's rule;
where the cited rule has several destinations and the ledger has no entry
yet, the record's rule must be one of them. The draft's tooling will give the
final verdict table itself (item #490); this reading is the stopgap until
then, and keeps no copy of the map or the ledger.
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

/-- The draft's rule maps: each old rule's surviving destinations, in map
order, read from `spec/next/rules/*.tsv`. -/
def readRoutes : IO (List (String × List String)) := do
  let entries ← System.FilePath.readDir "../spec/next/rules"
  let files := (entries.map (·.path)).toList.filter (·.extension == some "tsv")
  let mut routes : List (String × List String) := []
  for file in files do
    let lines := (← IO.FS.readFile file).splitOn "\n"
    for line in lines.drop 1 do
      match line.splitOn "\t" with
      | [old, _, disposition, new, _, _] =>
        if old != "-" then
          let dests := (routes.lookup old).getD []
          let dests := if disposition != "retire" && !dests.contains new then dests ++ [new] else dests
          routes := (old, dests) :: routes.filter (·.1 != old)
      | _ => pure ()
  return routes

/-- The verdict ledger's targets by case: the kind and the rule, if any. -/
def readLedger : IO (List (String × String × Option String)) := do
  let entries ← System.FilePath.readDir "../tests/conformance/next/ledger"
  let files := (entries.map (·.path)).toList.filter (·.extension == some "jsonl")
  let mut out : List (String × String × Option String) := []
  for file in files do
    for line in (← IO.FS.readFile file).splitOn "\n" do
      if line.toList.all Char.isWhitespace then continue
      let json ← match Lean.Json.parse line with
        | .ok j => pure j
        | .error e => throw (IO.userError s!"a ledger line of {file} is not JSON: {e}")
      let some id := (json.getObjValAs? String "id").toOption | continue
      let some target := (json.getObjVal? "target").toOption | continue
      let some kind := (target.getObjValAs? String "kind").toOption | continue
      out := (id, kind, (target.getObjValAs? String "rule").toOption) :: out
  return out

/-- A verdict's kind as a record of part L4 states it. -/
def kindOf (k : String) : String := if k == "run" then "accept" else k

/-- The problems of the records of the transcribed cases against the draft's
verdicts. -/
def checkCases (manifest : List (String × Lean.Json)) : IO (Array String × Nat) := do
  let routes ← readRoutes
  let ledger ← readLedger
  let mut problems : Array String := #[]
  let mut agree := 0
  for c in OwnFixture.cases do
    let some id := c.id | continue
    let entry := manifest.lookup id
    if let some m := entry then
      let cited := (m.getObjValAs? (List String) "rules").toOption.getD []
      if cited != c.oldRules then
        problems := problems.push s!"{id}: the record cites {c.oldRules}, the manifest case {cited}"
        continue
    let fromLedger := ledger.find? (·.1 == id)
    let verdict : Option (String × List String) :=
      match fromLedger with
      | some (_, kind, rule) => some (kindOf kind, rule.toList)
      | none =>
        match entry with
        | none => none
        | some m =>
          match (m.getObjVal? "expect").toOption with
          | none => none
          | some e =>
            let kind := (e.getObjValAs? String "kind").toOption.getD ""
            match (e.getObjValAs? String "rule").toOption with
            | some r => some (kindOf kind, (routes.lookup r).getD [r])
            | none => some (kindOf kind, [])
    match verdict with
    | none => problems := problems.push s!"{id}: no manifest case and no ledger entry gives it a verdict"
    | some (kind, rules) =>
      if kind != c.kind then
        problems := problems.push s!"{id}: the record's kind is {c.kind}, the draft's verdict {kind}"
      else if kind == "reject" && !(c.modelRule.map rules.contains).getD false then
        problems := problems.push s!"{id}: the record's rule is {c.modelRule}, the draft's verdict {rules}"
      else if kind == "reject" && fromLedger.isSome && rules.length != 1 then
        problems := problems.push s!"{id}: its ledger entry names no one rule"
      else agree := agree + 1
  return (problems, agree)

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
  let mut cases : List (String × Lean.Json) := []
  for line in manifest.splitOn "\n" do
    if line.toList.all Char.isWhitespace || line.startsWith "#" then continue
    if let .ok j := Lean.Json.parse line then
      if let some id := (j.getObjValAs? String "id").toOption then
        cases := (id, j) :: cases
  let (caseProblems, agree) ← checkCases cases
  let cited := OwnFixture.cases.filter (·.id.isSome)
  IO.println s!"runs: {agree} of {cited.length} cases transcribed for part L4 agree with the draft's verdicts"
  problems := problems ++ caseProblems
  if problems.isEmpty then
    return 0
  for p in problems do
    IO.eprintln p
  IO.eprintln s!"runs: {problems.size} problems"
  return 1
