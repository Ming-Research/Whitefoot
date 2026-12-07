import Lean.Data.Json
import WhitefootProof.Parser
import Fixtures.OldFragment
import Fixtures.CallFragment

/-!
`lake exe runs`, run from this directory, runs the machine of the model of
`spec/next/` (the library `Whitefoot`) on the conformance cases of the older
model's fragment (`fragment-cases.txt`), through the provisional rows of
`Fixtures/OldFragment.lean`. Each `run` case must end its execution with its
expected exit status, and each `accept` case must reach no stuck stop within
the step budget. The other cases are not run: a `reject` case has no
execution.

A second pass judges every case of the fragment by chapter 9's judgments
(part L6), through `Fixtures/CallFragment.lean`, against its verdict in the
redesigned language: the manifest's, with the verdict ledger
(`tests/conformance/next/ledger/`) laid over it and a cited rule mapped
through the rule map (`spec/next/rules/`), both read here and copied
nowhere (spec/next/README.md, "The overlay"). A `run` or `accept` case must
pass chapter 9; a `reject` case whose rule maps to a rule of chapter 9 must
be rejected by one of the rules it maps to; and any other `reject` case must
not be rejected by chapter 9, since another part's rule rejects it.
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

/-- The rules of chapter 9, part L6's. -/
def l6Rules : List String :=
  ["FN-1", "FN-11", "FN-7", "FN-10", "WAIT-1", "EFF-1", "EFF-2", "EFF-3", "EFF-5", "ERR-1", "ERR-2",
    "ERR-3", "HOST-2", "HOST-3"]

/-- The rows of every file of the rule map, each split at its tabs. -/
def ruleRows : IO (List (List String)) := do
  let mut rows : List (List String) := []
  for e in (← System.FilePath.readDir "../spec/next/rules") do
    if e.path.extension == some "tsv" then
      for line in (← IO.FS.readFile e.path).splitOn "\n" do
        let cells := line.splitOn "\t"
        if cells.length ≥ 4 && cells.head? != some "old" then
          rows := rows ++ [cells]
  return rows

/-- An old rule id's destinations: the distinct `new` of its rows that do not
retire; an id the map does not name is its own destination. -/
def destinations (rows : List (List String)) (old : String) : List String :=
  let ds := (rows.filterMap fun r =>
    match r with
    | o :: _ :: disp :: new :: _ => if o == old && disp != "retire" then some new else none
    | _ => none).eraseDups
  if ds.isEmpty then [old] else ds

/-- The entries of the verdict ledger, by case id. -/
def ledger : IO (List (String × Lean.Json)) := do
  let mut entries : List (String × Lean.Json) := []
  for e in (← System.FilePath.readDir "../tests/conformance/next/ledger") do
    if e.path.extension == some "jsonl" then
      for line in (← IO.FS.readFile e.path).splitOn "\n" do
        if line.toList.all Char.isWhitespace then continue
        match Lean.Json.parse line with
        | .ok j =>
          if let some id := (j.getObjValAs? String "id").toOption then
            entries := entries ++ [(id, j)]
        | .error err => throw (IO.userError s!"a ledger line is not JSON: {err}")
  return entries

/-- The rule a verdict names: its `rule`, or its first diagnostic's. -/
def verdictRule (expect : Lean.Json) : Option String :=
  match (expect.getObjValAs? String "rule").toOption with
  | some r => some r
  | none =>
    match (expect.getObjValAs? (Array Lean.Json) "diagnostics").toOption with
    | some ds => ds[0]?.bind fun d => (d.getObjValAs? String "rule").toOption
    | none => none

/-- Judge every case of the fragment by chapter 9 against its verdict under
the overlay; the problems found, and a line of counts. -/
def l6Pass (manifest : String) (listed : List String) : IO (Array String × String) := do
  let rows ← ruleRows
  let entries ← ledger
  let mut problems : Array String := #[]
  let mut judged := 0
  let mut passed := 0
  let mut rejectedByL6 := 0
  let mut leftToOthers := 0
  let mut unread := 0
  for line in manifest.splitOn "\n" do
    if line.toList.all Char.isWhitespace || line.startsWith "#" then continue
    let json ← match Lean.Json.parse line with
      | .ok j => pure j
      | .error e => throw (IO.userError s!"a manifest line is not JSON: {e}")
    let some id := (json.getObjValAs? String "id").toOption | continue
    unless listed.contains id do continue
    let entry := List.lookup id entries
    if let some en := entry then
      if (en.getObjValAs? Bool "removed").toOption == some true then continue
    let (expect?, fromLedger) := match entry.bind (fun en => (en.getObjVal? "target").toOption) with
      | some t => (some t, true)
      | none => ((json.getObjVal? "expect").toOption, false)
    let some expect := expect? | continue
    let some kind := (expect.getObjValAs? String "kind").toOption | continue
    let src ← IO.FS.readFile s!"../tests/conformance/cases/{id}.wf"
    match Whitefoot.parseProgram src with
    | .error _ => unread := unread + 1
    | .ok p =>
      judged := judged + 1
      let v := CallFragment.verdict p
      if kind == "run" || kind == "accept" then
        match v with
        | none => passed := passed + 1
        | some (f, r) => problems := problems.push s!"{id} ({kind}): chapter 9 rejects {f} by {r}"
      else if kind == "reject" then
        let rule := (verdictRule expect).getD ""
        let dests := if fromLedger then [rule] else destinations rows rule
        if dests.any l6Rules.contains then
          match v with
          | some (_, r) =>
            if dests.contains r then rejectedByL6 := rejectedByL6 + 1
            else problems := problems.push s!"{id} (reject {rule}): chapter 9 rejects it by {r}, not by {dests}"
          | none => problems := problems.push s!"{id} (reject {rule}): chapter 9 does not reject it"
        else
          match v with
          | none => leftToOthers := leftToOthers + 1
          | some (f, r) =>
            problems := problems.push s!"{id} (reject {rule}): chapter 9 rejects {f} by {r}, but {rule} is no rule of it"
  return (problems, s!"runs (chapter 9): {judged} fragment cases judged by L6: {passed} run or accept cases " ++
    s!"pass, {rejectedByL6} reject cases rejected by their chapter 9 rule, {leftToOthers} reject cases of " ++
    s!"other rules not rejected; {unread} cases the older parser does not read")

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
  let (l6Problems, l6Counts) ← l6Pass manifest listed
  IO.println l6Counts
  problems := problems ++ l6Problems
  if problems.isEmpty then
    return 0
  for p in problems do
    IO.eprintln p
  IO.eprintln s!"runs: {problems.size} problems"
  return 1
