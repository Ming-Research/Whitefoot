import Lean.Data.Json
import SpecText
import WhitefootProof.Parser
import Fixtures.OldFragment
import Fixtures.Types
import Fixtures.OwnershipCases
import Fixtures.Probes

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

Next, it checks the module model (part L13) in two sections.

- Section A judges graph formation on every case root with a `modules.wfg`
  and on the standard library, each graph read by the provisional reader
  (`Fixtures/GraphReader.lean`). Each case of `graphProbes` must fail with
  its rule; every other root must form, its bound unit's records being
  exactly the case's `module.wfm` and `.wf` files. A case whose expectation
  is a list of diagnostics, and a graph the reader cannot read whose
  expected rule is lexical, grammatical or canonical, are outside.
- Section C checks each probe of `Fixtures/Probes.lean` against the manifest
  as the draft reads it: `check-spec-next.py --overlay` writes each case's
  expectation through the ledger and the rule maps, and this program keeps
  no map or ledger logic of its own. A probe's kind must be its case's, and
  a rejecting probe's rule the rule its case's rule maps to, or one of that
  rule's destinations while the case owes a ledger entry. Each transcribed
  directory must have the graph records, files and records the reader reads
  from the case, and each transcribed bundle the case's file. The fixture
  choice's rule order must follow the draft's.

It last checks the record of each conformance case transcribed for part L4
(`Fixtures/OwnershipCases.lean`) against its case in the same overlay. A
record must cite the rules its manifest case cites, have the overlaid kind, a
`run` case counting as `accept`, and, for a rejection, the rule its case's
rule maps to, or one of that rule's destinations while the case owes a ledger
entry. A case the ledger removes, or one the overlay does not give, fails.
-/

namespace Kernel.Modules.Runs

def casesDir : System.FilePath := "../tests/conformance/cases"

def stdRootPath : System.FilePath := "../lib/std"

/-- The script that writes the overlay. -/
def overlayScript : String := "../.github/check-spec-next.py"

def fileKey (f : FileId) : String := "/".intercalate (f.1 ++ [f.2])

def dirKey (d : DirId) : String := "/".intercalate d

def isRecordName (n : String) : Bool := n == "module.wfm" || n.endsWith ".wf"

def underStd (d : DirId) : Bool := d.take Reader.stdDir.length == Reader.stdDir

def sorted (l : List String) : List String := sortBy (fun a b => decide (a < b)) l

/-- A bound unit's records, the standard library's left out or alone. -/
def unitRecords (u : BoundUnit) (std : Bool) : List String :=
  sorted (((u.records.flatMap (·.2)).filter fun f => underStd f.1 == std).map fileKey)

/-- A tree's record files, the standard library's left out or alone. -/
def treeRecords (h : Host) (std : Bool) : List String :=
  sorted ((h.files.filter fun f => underStd f.1 == std && isRecordName f.2).map fileKey)

/-- Each manifest case's id and expectation. -/
def expectations (manifest : String) : List (String × Lean.Json) :=
  (manifest.splitOn "\n").filterMap fun line =>
    match Lean.Json.parse line with
    | .ok j =>
      match (j.getObjValAs? String "id").toOption, (j.getObjVal? "expect").toOption with
      | some id, some e => some (id, e)
      | _, _ => none
    | .error _ => none

structure SectionA where
  roots : Nat := 0
  rejected : Nat := 0
  formed : Nat := 0
  outside : Nat := 0
  problems : Array String := #[]

/-- Graph formation on every case root and on the standard library. -/
def sectionA (manifest : String) : IO SectionA := do
  let expects := expectations manifest
  let mut a : SectionA := {}
  let ids := sorted ((← casesDir.readDir).toList.map (·.fileName))
  for id in ids do
    unless (← (casesDir / id / "modules.wfg").pathExists) do continue
    a := { a with roots := a.roots + 1 }
    let expect := (expects.lookup id).getD .null
    if (expect.getObjVal? "diagnostics").toOption.isSome then
      a := { a with outside := a.outside + 1 }
      continue
    let rule := (expect.getObjValAs? String "rule").toOption.getD ""
    let expected := Fixtures.graphProbes.find? (·.id == id)
    match ← Reader.readModuleProgram (casesDir / id) stdRootPath with
    | .error why =>
      if rule.startsWith "GRAM-" || rule.startsWith "FORM-" || rule.startsWith "LEX-" then
        a := { a with outside := a.outside + 1 }
      else
        a := { a with problems := a.problems.push s!"{id}: the reader does not read a graph record: {why}" }
    | .ok p =>
      match boundUnit p, expected with
      | .reject r, some e =>
        if e.rule == some r.rule then a := { a with rejected := a.rejected + 1 }
        else
          let why := s!"{id}: graph formation rejects with {r.rule} {r.payload}, expected {e.rule.getD ""}"
          a := { a with problems := a.problems.push why }
      | .reject r, none =>
        a := { a with problems := a.problems.push s!"{id}: graph formation rejects with {r.rule} {r.payload}" }
      | .input why, _ => a := { a with problems := a.problems.push s!"{id}: an input failure: {why}" }
      | .ok _, some e =>
        a := { a with problems := a.problems.push s!"{id}: graph formation passes, expected {e.rule.getD ""}" }
      | .ok u, none =>
        if unitRecords u false == treeRecords p.host false then a := { a with formed := a.formed + 1 }
        else
          let why := s!"{id}: the bound unit's records {unitRecords u false} are not the case's {treeRecords p.host false}"
          a := { a with problems := a.problems.push why }
  match ← Reader.readStdProgram stdRootPath with
  | .error why => a := { a with problems := a.problems.push s!"lib/std: the reader does not read its graph: {why}" }
  | .ok p =>
    match boundUnit p with
    | .ok u =>
      unless unitRecords u true == treeRecords p.host true do
        let why := s!"lib/std: the bound unit's records {unitRecords u true} are not the library's {treeRecords p.host true}"
        a := { a with problems := a.problems.push why }
    | .reject r => a := { a with problems := a.problems.push s!"lib/std: graph formation rejects with {r.rule} {r.payload}" }
    | .input why => a := { a with problems := a.problems.push s!"lib/std: an input failure: {why}" }
  return a

/-- A case as the overlay gives it. -/
structure Overlaid where
  source : String
  kind : String
  owed : Bool
  removed : Bool
  rejectionRules : List String

def overlaid (j : Lean.Json) : Option (String × Overlaid) := do
  let id ← (j.getObjValAs? String "id").toOption
  let source ← (j.getObjValAs? String "source").toOption
  let kind := ((j.getObjVal? "expect").toOption.bind fun e => (e.getObjValAs? String "kind").toOption).getD ""
  let owed ← (j.getObjValAs? Bool "owed").toOption
  let removed ← (j.getObjValAs? Bool "removed").toOption
  let rules ← (j.getObjValAs? (Array String) "rejection_rules").toOption
  pure (id, { source, kind, owed, removed, rejectionRules := rules.toList })

/-- The overlay `check-spec-next.py --overlay` writes, or why there is none. -/
def readOverlay : IO (Except String (List (String × Overlaid))) := do
  let (_, path) ← IO.FS.createTempFile
  let out ← IO.Process.output { cmd := "python3", args := #["-B", overlayScript, "--overlay", path.toString] }
  if out.exitCode != 0 then
    IO.FS.removeFile path
    return .error s!"{overlayScript} --overlay exited with {out.exitCode}: {out.stderr}"
  let text ← IO.FS.readFile path
  IO.FS.removeFile path
  let mut cases : List (String × Overlaid) := []
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    match Lean.Json.parse line with
    | .error e => return .error s!"an overlay line is not JSON: {e}"
    | .ok j =>
      match overlaid j with
      | some c => cases := c :: cases
      | none => return .error s!"an overlay line lacks a field: {line}"
  return .ok cases.reverse

/-- Whether `xs` occurs in `ys` in order. -/
def isSubsequence : List String → List String → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then isSubsequence xs ys else isSubsequence (x :: xs) ys

/-- The problems of a transcribed directory: its graph records, files,
directories and records against what the reader reads from the case. -/
def transcriptionProblems (id : String) (p : Program) : IO (List String) := do
  match ← Reader.readModuleProgram (casesDir / id) stdRootPath with
  | .error why => return [s!"{id}: the reader does not read the case: {why}"]
  | .ok q =>
    let caseFiles (h : Host) := sorted ((h.files.filter fun f => !underStd f.1).map fileKey)
    let caseDirs (h : Host) := sorted ((h.dirs.filter fun d => !underStd d).map dirKey)
    let records := sorted (((p.records.map (·.1)).filter fun f => !underStd f.1).map fileKey)
    let mut ps : List String := []
    unless Reader.graphShape (p.graphAt []) == Reader.graphShape (q.graphAt []) do
      ps := ps ++ [s!"{id}: the transcribed graph record is not the case's"]
    unless Reader.graphShape (p.graphAt Reader.stdDir) == Reader.graphShape (q.graphAt Reader.stdDir) do
      ps := ps ++ [s!"{id}: the standard library fixture's graph record is not lib/std's"]
    unless caseFiles p.host == caseFiles q.host do
      ps := ps ++ [s!"{id}: the transcribed files {caseFiles p.host} are not the case's {caseFiles q.host}"]
    unless caseDirs p.host == caseDirs q.host do
      ps := ps ++ [s!"{id}: the transcribed directories {caseDirs p.host} are not the case's {caseDirs q.host}"]
    unless records == treeRecords q.host false do
      ps := ps ++ [s!"{id}: the transcribed records {records} are not the case's {treeRecords q.host false}"]
    return ps

/-- The problems of one probe against its case's overlay line. -/
def probeProblems (cases : List (String × Overlaid)) (pr : Fixtures.Probe) : IO (List String) := do
  match cases.lookup pr.id with
  | none => return [s!"{pr.id}: the overlay has no such case"]
  | some o =>
    let mut ps : List String := []
    if o.removed then ps := ps ++ [s!"{pr.id}: the ledger removes the case"]
    let kindAgrees := match pr.kind with
      | .accept => o.kind == "accept" || o.kind == "run"
      | .reject => o.kind == "reject"
    unless kindAgrees do ps := ps ++ [s!"{pr.id}: the probe's kind is not the case's {o.kind}"]
    match pr.kind, pr.rule with
    | .reject, some r =>
      if o.owed then
        unless o.rejectionRules.contains r do
          ps := ps ++ [s!"{pr.id}: {r} is not among the destinations {o.rejectionRules} of the case's rule"]
      else
        unless o.rejectionRules == [r] do
          ps := ps ++ [s!"{pr.id}: {r} is not the rule {o.rejectionRules} the case's rule maps to"]
    | .reject, none => ps := ps ++ [s!"{pr.id}: a rejecting probe names no rule"]
    | .accept, _ => pure ()
    match pr.program with
    | none => pure ()
    | some p =>
      match p.main with
      | .bundle [f] =>
        unless f.1 == [] && f.2 == s!"{pr.id}.wf" && o.source == s!"tests/conformance/cases/{f.2}" do
          ps := ps ++ [s!"{pr.id}: the transcribed bundle {fileKey f} is not the case's {o.source}"]
      | .bundle _ => ps := ps ++ [s!"{pr.id}: a transcribed bundle of several records"]
      | .graph _ =>
        if o.source == s!"tests/conformance/cases/{pr.id}" then
          ps := ps ++ (← transcriptionProblems pr.id p)
        else ps := ps ++ [s!"{pr.id}: the case {o.source} is not a directory"]
    return ps

structure SectionC where
  checked : Nat := 0
  constructed : Nat := 0
  problems : Array String := #[]

/-- The probes against the overlay, and the fixture choice's rule order
against the draft's. -/
def sectionC (overlay : Except String (List (String × Overlaid))) : IO SectionC := do
  let mut c : SectionC := {}
  let draft := (parseSpec (← IO.FS.readFile "../spec/next/kernel-spec.md")).toList.map (·.id)
  unless isSubsequence Fixtures.ruleOrder draft do
    c := { c with problems := c.problems.push "the fixture choice's rule order is not the draft's" }
  match overlay with
  | .error why => c := { c with problems := c.problems.push why }
  | .ok cases =>
    for pr in Fixtures.probes do
      if !pr.inManifest then
        c := { c with constructed := c.constructed + 1 }
        continue
      let ps ← probeProblems cases pr
      if ps.isEmpty then c := { c with checked := c.checked + 1 }
      else c := { c with problems := c.problems ++ ps.toArray }
  if c.checked == 0 then
    c := { c with problems := c.problems.push "no module probe was checked" }
  return c

end Kernel.Modules.Runs

open Kernel

/-- The steps a case may take, as the older model's comparison allows. -/
def budget : Nat := 10000000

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

/-- The problems of the records of the transcribed cases against their cases
in the overlay, and how many agree. -/
def checkCases (manifest : List (String × Lean.Json)) (overlay : List (String × Modules.Runs.Overlaid)) :
    Array String × Nat := Id.run do
  let mut problems : Array String := #[]
  let mut agree := 0
  for c in OwnFixture.cases do
    let some id := c.id | continue
    if let some m := manifest.lookup id then
      let cited := (m.getObjValAs? (List String) "rules").toOption.getD []
      if cited != c.oldRules then
        problems := problems.push s!"{id}: the record cites {c.oldRules}, the manifest case {cited}"
        continue
    match overlay.lookup id with
    | none => problems := problems.push s!"{id}: the overlay has no such case"
    | some o =>
      let kind := if o.kind == "run" then "accept" else o.kind
      let ruleAgrees :=
        if o.owed then (c.modelRule.map o.rejectionRules.contains).getD false
        else o.rejectionRules == c.modelRule.toList
      if o.removed then
        problems := problems.push s!"{id}: the ledger removes the case"
      else if kind != c.kind then
        problems := problems.push s!"{id}: the record's kind is {c.kind}, the draft's verdict {o.kind}"
      else if kind == "reject" && !ruleAgrees then
        problems := problems.push s!"{id}: the record's rule is {c.modelRule}, the draft's verdict {o.rejectionRules}"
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
  let overlay ← Kernel.Modules.Runs.readOverlay
  let a ← Kernel.Modules.Runs.sectionA manifest
  IO.println (s!"runs, section A: {a.roots} case roots with a graph record: {a.rejected} rejected by graph " ++
    s!"formation with their rules, {a.formed} formed with their records, {a.outside} outside; " ++
    s!"lib/std judged")
  let c ← Kernel.Modules.Runs.sectionC overlay
  IO.println (s!"runs, section C: {c.checked} module probes agree with the manifest as the draft reads it, " ++
    s!"{c.constructed} constructed probe outside the manifest")
  problems := problems ++ a.problems ++ c.problems
  if let .ok overlaid := overlay then
    let cases := (manifest.splitOn "\n").filterMap fun line =>
      match Lean.Json.parse line with
      | .ok j => (j.getObjValAs? String "id").toOption.map (·, j)
      | .error _ => none
    let (caseProblems, agree) := checkCases cases overlaid
    let transcribed := OwnFixture.cases.filter (·.id.isSome)
    IO.println s!"runs: {agree} of {transcribed.length} cases transcribed for part L4 agree with the draft's verdicts"
    problems := problems ++ caseProblems
  if problems.isEmpty then
    return 0
  for p in problems do
    IO.eprintln p
  IO.eprintln s!"runs: {problems.size} problems"
  return 1
