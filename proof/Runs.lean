import Lean.Data.Json
import Fixtures.Provisional
import Fixtures.FragmentRelations
import SpecText
import Overlay
import Fixtures.Types
import Fixtures.OwnershipCases
import Fixtures.Probes
import Fixtures.CallFragment
import WhitefootProof.Parser
import Fixtures.ConcurrencyCases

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

Each relation an accept or run case writes, a requirement, a postcondition, a
loop header invariant or an invariant statement, is read off its derivation
tree as part L7's tree (`RelRead.lean`) and must be formed at its place under
part L7's REL-5 (`Fixtures/FragmentRelations.lean`). While the machine runs
such a case, a monitor evaluates with part L7's meaning each instance where
REL-3's place table owes it: a function's requirements at the first point of
each of its activations, its postconditions at each return, with its
parameters at entry and its result binder holding the returned value, a
loop's header invariants at each input of its header, and an invariant
statement at the point the transfer that passes it reaches, in that state,
since it makes no step. Such a case runs on the same rows with each point
carrying what the walk to it passed (`sourceRowWith`, `Passed`), so that
each step tells the monitor what it owes. Every case is accepted, so by
SAFE-2 each instance holds at each arrival, its owed reads defined; one that
does not fails the case. This catches a meaning that makes a true instance
false, and not one that makes a false instance true, which the probes of
`Fixtures/Relations.lean` catch. The monitor prints, for each place, the
relations written, those evaluated at least once and the instances
evaluated, fails when a place has none evaluated, and lists each relation
never evaluated. Before the cases it runs its own probe, `entryProbe`, whose
postcondition reads a parameter its function sets, which no case of the
fragment reaches.

It then compares the probes of part L3 (`Fixtures/Types.lean`) with their
cases' verdicts: a probe that accepts matches a case of kind `accept` or
`run`; a probe that rejects matches a case of kind `reject`, with the same
rule where the probe compares it, and with the repair part the case's doc
names. Each case a probe or the list of cases not probed names must be in the
manifest.

Then it checks the module model (part L13) in two sections, and last the
transcribed cases of chapters 12 and 7 (parts L12 and L4).

- Section A judges graph formation on every case root with a `modules.wfg`
  and on the standard library, each graph read by the provisional reader
  (`Fixtures/GraphReader.lean`). Each case of `graphProbes` must fail with
  its rule; every other root must form, its bound unit's records being
  exactly the case's `module.wfm` and `.wf` files. A case whose expectation
  is a list of diagnostics, and a graph the reader cannot read whose
  expected rule is lexical, grammatical or canonical, are outside.
- Section C checks each probe of `Fixtures/Probes.lean` against the manifest
  as the draft reads it: `check-spec-next.py --overlay` writes each case's
  expectation through the ledger and the rule maps, `Overlay.lean` reads it,
  and this program keeps no map or ledger logic of its own. A probe's case
  must be in the table, which a case the ledger removes is not; its kind must
  be its case's, and a rejecting probe's rule the rule its case's rule maps
  to, or one of that rule's destinations while the case owes a ledger entry. Each transcribed
  directory must have the graph records, files and records the reader reads
  from the case, and each transcribed bundle the case's file. The fixture
  choice's rule order must follow the draft's.
- The records of `Fixtures/ConcurrencyCases.lean` are checked against the
  same overlay, which also holds the cases a ledger entry adds. Each record's
  case must be in the table, which a case the ledger removes is not, with the
  record's kind; the model's
  verdict must be that kind, a reject's rejection naming the record's rule,
  which must be the rule its case's rule maps to, or one of that rule's
  destinations while the case owes a ledger entry, and a run's script must
  reach the case's exit.
- The record of each case transcribed for part L4
  (`Fixtures/OwnershipCases.lean`) is checked against its case in the same
  overlay. A record must cite the rules its manifest case cites, have the
  overlaid kind, a `run` case counting as `accept`, and, for a rejection, the
  rule its case's rule maps to, or one of that rule's destinations while the
  case owes a ledger entry. A case the ledger removes, or one the overlay does
  not give, fails.

A last pass judges every case of the fragment by chapter 9's judgments
(part L6), through `Fixtures/CallFragment.lean`, against its verdict as the
draft reads it, the overlay `check-spec-next.py --overlay` writes. A `run`
or `accept` case must pass chapter 9; a `reject` case whose rule becomes a
rule of chapter 9 must be rejected by one of the rules it may become; and any
other `reject` case must not be rejected by chapter 9, since another part's
rule rejects it. A case the ledger removes is not judged.
-/

namespace Kernel.Modules.Runs

def casesDir : System.FilePath := "../tests/conformance/cases"

def stdRootPath : System.FilePath := "../lib/std"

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
def probeProblems (cases : List Overlay.Case) (pr : Fixtures.Probe) : IO (List String) := do
  match cases.find? (·.id == pr.id) with
  | none => return [s!"{pr.id}: the overlay has no such case: the manifest lacks it or the ledger removes it"]
  | some o =>
    let mut ps : List String := []
    let rejectionRules := o.rejections.flatMap fun rs => rs
    let kindAgrees := match pr.kind with
      | .accept => o.kind == "accept" || o.kind == "run"
      | .reject => o.kind == "reject"
    unless kindAgrees do ps := ps ++ [s!"{pr.id}: the probe's kind is not the case's {o.kind}"]
    match pr.kind, pr.rule with
    | .reject, some r =>
      if o.owed then
        unless rejectionRules.contains r do
          ps := ps ++ [s!"{pr.id}: {r} is not among the destinations {rejectionRules} of the case's rule"]
      else
        unless rejectionRules == [r] do
          ps := ps ++ [s!"{pr.id}: {r} is not the rule {rejectionRules} the case's rule maps to"]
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

/-- The probes against the manifest as `overlay` gives it, and the fixture
choice's rule order against the draft's. -/
def sectionC (overlay : Except String (List Overlay.Case)) : IO SectionC := do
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

namespace Kernel.CallRuns

/-- The rules of chapter 9, part L6's. -/
def l6Rules : List String :=
  ["FN-1", "FN-11", "FN-7", "FN-10", "WAIT-1", "EFF-1", "EFF-2", "EFF-3", "EFF-5", "ERR-1", "ERR-2",
    "ERR-3", "HOST-2", "HOST-3"]

/-- Judge every case of the fragment by chapter 9 against its verdict in the
overlay; the problems found, and a line of counts. -/
def l6Pass (listed : List String) (overlay : Except String (List Overlay.Case)) :
    IO (Array String × String) := do
  let cases ← match overlay with
    | .ok cs => pure cs
    | .error why => return (#[why], "runs (chapter 9): no overlay")
  let mut problems : Array String := #[]
  let mut judged := 0
  let mut passed := 0
  let mut rejectedByL6 := 0
  let mut leftToOthers := 0
  let mut unread := 0
  for o in cases do
    let id := o.id
    unless listed.contains id do continue
    let kind := o.kind
    let src ← IO.FS.readFile s!"../{o.source}"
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
        let dests := o.rejections.flatMap fun rs => rs
        if dests.any l6Rules.contains then
          match v with
          | some (_, r) =>
            if dests.contains r then rejectedByL6 := rejectedByL6 + 1
            else problems := problems.push s!"{id} (reject {dests}): chapter 9 rejects it by {r}"
          | none => problems := problems.push s!"{id} (reject {dests}): chapter 9 does not reject it"
        else
          match v with
          | none => leftToOthers := leftToOthers + 1
          | some (f, r) =>
            problems := problems.push s!"{id} (reject {dests}): chapter 9 rejects {f} by {r}, but no rule of it is among {dests}"
      else problems := problems.push s!"{id}: the overlay gives the kind {kind}"
  return (problems, s!"runs (chapter 9): {judged} fragment cases judged by L6: {passed} run or accept cases " ++
    s!"pass, {rejectedByL6} reject cases rejected by their chapter 9 rule, {leftToOthers} reject cases of " ++
    s!"other rules not rejected; {unread} cases the older parser does not read")

end Kernel.CallRuns

open Kernel

/-- The steps a case may take, as the older model's comparison allows. -/
def budget : Nat := 10000000

def stopText : Stop → String
  | .waits _ => "waits"
  | .exhausted => "exhausted"
  | .ended => "ended"
  | .stuck why => s!"stuck: {why}"

def describe {P : Type} : Outcome P → String
  | .ended _ _ => "ended with a value that reports no exit status"
  | .stopped ss _ => "stopped, " ++ ", ".intercalate (ss.map fun (s, x) => s!"strand {s} {stopText x}")
  | .outOfFuel _ => s!"took {budget} steps without ending"

/-- The problem of one transcribed case of chapter 12 against its case `o` in
the overlay, if any. -/
def caseProblem (c : Probe.Cases.Case) (o : Overlay.Case) : Option String :=
  let rejectionRules := o.rejections.flatMap fun rs => rs
  let expected : Option Probe.Cases.Kind := match o.kind with
    | "accept" => some .accept
    | "reject" => some .reject
    | "run" => some .run
    | _ => none
  if expected != some c.kind then
    some s!"the case's kind is {o.kind}, the record's {reprStr c.kind}"
  else
    match c.kind, c.verdict with
    | .reject, .reject r =>
      -- As for a probe: one of the destinations while the case owes a
      -- ledger entry, else the one rule its case's rule maps to.
      let fits := if o.owed then rejectionRules.contains c.rule else rejectionRules == [c.rule]
      if r.rule != c.rule then some s!"the model rejects with {r.rule}, the record says {c.rule}"
      else if fits then none
      else if o.owed then some s!"{c.rule} is not among the destinations {rejectionRules} of the case's rule"
      else some s!"{c.rule} is not the rule {rejectionRules} the case's rule maps to"
    | .accept, .accept => none
    | .run, .exit code =>
      match o.exit with
      | none => some "the case gives no exit status"
      | some e => if code == some e then none else some s!"the run ends with {code}, the case's exit is {e}"
    | _, .reject r => some s!"the model rejects with {r.rule} at {r.location}: {r.payload}"
    | _, _ => some s!"the model's verdict is not a {o.kind}"

/-- The problems of the transcribed cases of chapter 12 against the overlay,
each a line. -/
def checkCases (cases : List Overlay.Case) : Array String :=
  Probe.Cases.all.toArray.filterMap fun c =>
    let problem := match cases.find? (·.id == c.id) with
      | none => some "the overlay has no such case: the manifest lacks it or the ledger removes it"
      | some o => caseProblem c o
    problem.map fun p => s!"{c.id} (Fixtures/ConcurrencyCases.lean): {p}"

/-- What the checks read of a run's outcome: the value it ended with, whether
a strand stopped stuck, how it ended, and the outcome as a report describes
it. -/
structure Ending where
  value : Option Held
  stuck : Bool
  kept : String
  text : String

def Ending.of {P : Type} (o : Outcome P) : Ending :=
  { value := match o with
      | .ended h _ => some h
      | _ => none,
    stuck := match o with
      | .stopped ss _ => ss.any fun (_, x) => match x with | .stuck _ => true | _ => false
      | _ => false,
    kept := match o with
      | .ended _ _ => "ended"
      | .stopped _ _ => "stopped"
      | .outOfFuel _ => "out of steps",
    text := describe o }

/-- The names a relation reads, a range clause's bound variables among them
where its ranges or relations read them. -/
def statedNames : Stated → List String
  | .rel r => r.names
  | .range c =>
    c.binders.flatMap (fun b => b.lo.names ++ b.hi.names) ++ c.guards.flatMap Rel.names ++
      c.concl.flatMap Rel.names

/-- A relation a case writes, prepared once for the monitor: its place among
the case's relations, where it is written, its name in reports, what it
states with its measures read, the reads it owes [REL-4], and the bindings
it reads, each with its source name, binder name, type, and whether it is a
parameter, which every place reads at its value at entry [MSR-3, REL-3]. -/
structure Owed where
  index : Nat
  written : Fixture.Written
  key : String
  stated : Option Stated
  owed : List Term
  reads : List (String × String × Whitefoot.Ty × Bool)

/-- Prepare a written relation, the `index`th of its case. A counted loop's
header invariants also read its binder, bound at the header. -/
def prepare (index : Nat) (w : Fixture.Written) : Owed :=
  let stated := w.resolved
  let names := ((stated.map statedNames).getD []).eraseDups
  let tys := w.fn.scopeTys w.pos
  let scope := scopeAt w.fn.fn w.pos
  let counted : List (String × String) :=
    match w.place, stmtAt w.fn.fn.body w.pos with
    | .headerInvariant, some s =>
      if s.stmt.prod == "for_stmt" then (bindsIn s 0).map fun x => (x, binderName x (w.pos ++ [0])) else []
    | _, _ => []
  let reads := names.filterMap fun x =>
    match List.lookup x counted with
    | some b => some (x, b, Whitefoot.Ty.int .u64, false)
    | none =>
      match List.lookup x scope, List.lookup x tys with
      | some b, some ty => some (x, b, ty, w.fn.fn.params.contains b)
      | _, _ => none
  { index, written := w, key := w.key, stated, reads, owed := (stated.map Stated.owedReads).getD [] }

/-- What the monitor knows of a case before it runs: its code, its
functions, and each function's relations. -/
structure Case where
  code : SourceCode
  fns : List Fixture.FnInfo
  rels : List (String × List Owed)
  count : Nat

/-- Prepare a case's relations from its derivation tree. -/
def Case.of (tree : Tree) : Case :=
  let src := readSource tree
  let fns := Fixture.fnInfos tree src
  let written := fns.flatMap Fixture.fnRelations
  let owed := written.zipIdx.map fun (w, i) => prepare i w
  { code := Fixture.codeOf src, fns,
    rels := fns.map fun f => (f.fn.name, owed.filter (·.written.fn.fn.name == f.fn.name)),
    count := owed.length }

/-- A case's code as the monitor runs it: the construct table's rows, each
point a row goes to carrying what the walk to it passed (`sourceRowWith`), so
that every step tells the monitor which loop headers and invariant
statements it passed. The points and steps are those of `SourceCode`. -/
structure Watched where
  code : SourceCode

/-- A point of a watched program, with what the walk to it passed. -/
abbrev WPt := SourcePt × List Passed

instance : Code Watched WPt where
  entry c :=
    match c.code.source.fn? "main" with
    | some f => entryWith f
    | none => ({ fn := "main", pos := [] }, [])
  rowAt c pt act := sourceRowWith Prod.mk c.code.params c.code.source c.code.memo pt.1 act

/-- What the monitor of one run keeps. -/
structure Watch where
  /-- The store at the entry of each activation that has not returned,
  newest first. -/
  entries : List (ActId × Store) := []
  /-- Whether each relation of the case was evaluated, by its index. -/
  evaluated : Array Bool := #[]
  /-- How many instances of each relation were evaluated, by its index. -/
  instances : Array Nat := #[]
  /-- Each instance that did not hold. -/
  failures : Array String := #[]

/-- A held value, as a report shows it. -/
def showHeld : Held → String
  | .owned (.int _ _ z) => toString z
  | .owned (.agg _ t ps) => s!"an aggregate with tag {t} and {ps.length} parts"
  | .owned _ => "a value"
  | .ref _ => "a reference"
  | .range _ _ => "a range reference"

/-- The roots a relation reads in an activation, each in the store its
place's row reads it in (`PlaceKind.storeOf`): a parameter at its value at
the activation's entry, any other binding at its value at the point. -/
def rootsOf (o : Owed) (act : ActId) (entry now : Store) : List (RootEntry Fixture.fragmentSetting) :=
  o.reads.filterMap fun (x, b, ty, param) =>
    let store := o.written.place.storeOf (if param then .parameter else .live) entry now
    (store.get? (Place.binding act b)).map fun h =>
      { name := x, root := .binding act b, held := h, ty }

/-- Evaluate one owed instance, with these roots besides the bindings it
reads. -/
def judge (w : Watch) (o : Owed) (act : ActId) (entry now : Store)
    (extra : List (RootEntry Fixture.fragmentSetting)) : Watch :=
  let w := { w with evaluated := w.evaluated.modify o.index fun _ => true,
                    instances := w.instances.modify o.index (· + 1) }
  let roots := extra ++ rootsOf o act entry now
  let fr : RelFrame Fixture.fragmentSetting := { entry, now, history := (), roots }
  let failed := fun (why : String) =>
    if w.failures.size ≥ 20 then w
    else
      let values := ", ".intercalate (roots.map fun e => s!"{e.name} = {showHeld e.held}")
      { w with failures := w.failures.push s!"{o.key}: {why}, with {values}" }
  match o.stated with
  | none => failed "not a relation of part L7"
  | some st =>
    if !(o.owed.all fun t => t.definedIn Fixture.fragmentSetting fr) then
      failed "a read it owes is not defined"
    else
      match st with
      | .rel rel =>
        match evalRel Fixture.fragmentSetting fr rel with
        | some true => w
        | some false => failed "it is false"
        | none => failed "it has no truth value"
      | .range c => if decideRange Fixture.fragmentSetting fr c then w else failed "it is false"

/-- Evaluate the relations of one place of a function written at `pos`. -/
def judgeAll (c : Case) (w : Watch) (fn : String) (place : PlaceKind) (pos : SPos)
    (act : ActId) (entry now : Store) (extra : List (RootEntry Fixture.fragmentSetting) := []) : Watch :=
  ((List.lookup fn c.rels).getD []).foldl (fun w o =>
    if o.written.place == place && o.written.pos == pos then judge w o act entry now extra else w) w

/-- Evaluate what a transfer passed, in the state where it lands: each
header's invariants and each invariant statement. -/
def passes (c : Case) (act : ActId) (fn : String) (passed : List Passed) (now : Store) (w : Watch) : Watch :=
  if passed.isEmpty then w
  else
    let entry := (List.lookup act w.entries).getD now
    passed.foldl (fun w x =>
      match x with
      | .header q => judgeAll c w fn .headerInvariant q act entry now
      | .invariant q => judgeAll c w fn .localInvariant q act entry now) w

/-- The running frame of the machine's one strand. -/
def topFrame {P : Type} (m : Machine P) : Option (Kernel.Frame P) :=
  match m.strands with
  | [st] => st.frames.head?
  | _ => none

/-- At a return from the running frame `f`, evaluate its function's
postconditions over the store its return row leaves, before the activation's
bindings go, with its parameters at entry and its result binder holding the
returned value; then the activation's entry store is no longer kept. -/
def returned (c : Case) (st : Kernel.Strand WPt) (f : Kernel.Frame WPt) (store : Store) (w : Watch) :
    Watch :=
  let fn := f.point.1.fn
  let entry := List.lookup f.act w.entries
  let w := { w with entries := w.entries.filter (·.1 != f.act) }
  match execRow st.reach (sourceRowWith Prod.mk c.code.params c.code.source c.code.memo f.point.1 f.act)
      store [] with
  | .ok atExit _ (.ret [h]) =>
    let result : List (RootEntry Fixture.fragmentSetting) :=
      match (c.fns.find? (·.fn.name == fn)).map (·.results) with
      | some [(x, ty)] => [{ name := x, root := .binding f.act "%exit", held := h, ty }]
      | _ => []
    judgeAll c w fn .postcondition [] f.act (entry.getD atExit) atExit result
  | _ => w

/-- Observe one step from `m` to `m'` and evaluate what it owes. The fragment
runs one strand, and its rows make only transfers, calls and returns: a
transfer, with the bindings whose scope it leaves recorded and no release
under the provisional parameters, moves the running frame to a point, a call pushes the callee's
frame at its first point, and a return pops the running frame, or ends the
execution where it is the entry's. Each point the step reaches carries what
the walk to it passed, owed in the state the step leaves; a call also owes the
callee's requirements, and a return the returning function's
postconditions. -/
def observe (c : Case) (m m' : Machine WPt) (w : Watch) : Watch :=
  match m.strands, m'.strands with
  | [st], [st'] =>
    match st.pending, st.mode, st.frames, st'.frames with
    | [], .run, f :: callers, frames' =>
      if m'.ended.isSome || decide (frames'.length ≤ callers.length) then
        let w := returned c st f m.store w
        match frames', m'.ended with
        | g :: _, none => passes c g.act g.point.1.fn g.point.2 m'.store w
        | _, _ => w
      else
        match frames' with
        | g :: _ =>
          if frames'.length == callers.length + 1 then
            passes c g.act g.point.1.fn g.point.2 m'.store w
          else
            let w := { w with entries := (g.act, m'.store) :: w.entries }
            let w := judgeAll c w g.point.1.fn .requirement [] g.act m'.store m'.store
            passes c g.act g.point.1.fn g.point.2 m'.store w
        | [] => w
    | _, _, _, _ => w
  | _, _ => w

/-- Run with the monitor for at most `fuel` steps, as `runFrom` runs. -/
def watchFrom (c : Case) : Nat → Machine WPt → Watch → Outcome WPt × Watch
  | 0, m, w => (.outOfFuel m, w)
  | n + 1, m, w =>
    match m.ended with
    | some v => (.ended v m, w)
    | none =>
      match pick (Watched.mk c.code) {} m with
      | some m' => watchFrom c n m' (observe c m m' w)
      | none => (.stopped (stopsOf (Watched.mk c.code) {} m) m, w)

/-- Run a case with the monitor: the entry's requirements and what the walk
to its first point passes are owed at the start. -/
def watchRun (c : Case) : Outcome WPt × Watch :=
  let m := Machine.start (Watched.mk c.code) false
  let w : Watch := { evaluated := Array.replicate c.count false, instances := Array.replicate c.count 0 }
  let w := match topFrame m with
    | some f =>
      let w := { w with entries := [(f.act, m.store)] }
      let w := judgeAll c w f.point.1.fn .requirement [] f.act m.store m.store
      passes c f.act f.point.1.fn f.point.2 m.store w
    | none => w
  watchFrom c budget m w

/-- The monitor's own probe of MSR-3. No case of the fragment reaches a
postcondition that reads a parameter its function sets, so this program
does: `kept`'s postcondition holds where `count` is read at its value at the
function's entry, 5, and is false where it is read at the exit, where `set`
has made it 1. -/
def entryProbe : String :=
  "fn kept(count: u64) -> total: u64 pure contract {\n" ++
  "  ensures total == count;\n" ++
  "} {\n" ++
  "  let saved = count;\n" ++
  "  set count = 1_u64;\n" ++
  "  return saved;\n" ++
  "}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n" ++
  "  let total = kept(count: 5_u64);\n" ++
  "  return std::process::exit_status(code: 0_u8);\n" ++
  "}\n"

/-- The problems the monitor's probe finds: none when its one postcondition
is evaluated and holds. -/
def monitorProbeProblems : List String :=
  match judgeRecord .source (entryProbe.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ =>
    let (_, w) := watchRun (Case.of tree)
    (if w.evaluated.toList == [true] then [] else ["the monitor's probe: its postcondition was not evaluated"]) ++
      w.failures.toList.map fun f => s!"the monitor's probe: {f}"
  | _ => ["the monitor's probe: part L2's syntactic stages reject it"]

/-- The places a run evaluates, as a report names them. -/
def places : List (PlaceKind × String) :=
  [(.requirement, "requires"), (.postcondition, "ensures"),
   (.headerInvariant, "loop header invariants"), (.localInvariant, "invariant statements")]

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

/-- The problems of the records of the cases transcribed for part L4 against
their cases in the overlay, and how many agree. A case the ledger removes has
no line in the overlay, so it is reported as not in it. -/
def checkOwnershipCases (manifest : List (String × Lean.Json)) (overlay : List Overlay.Case) :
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
    match overlay.find? (·.id == id) with
    | none => problems := problems.push s!"{id}: the overlay has no such case: the manifest lacks it or the ledger removes it"
    | some o =>
      let rejectionRules := o.rejections.flatMap fun rs => rs
      let kind := if o.kind == "run" then "accept" else o.kind
      let ruleAgrees :=
        if o.owed then (c.modelRule.map rejectionRules.contains).getD false
        else rejectionRules == c.modelRule.toList
      if kind != c.kind then
        problems := problems.push s!"{id}: the record's kind is {c.kind}, the draft's verdict {o.kind}"
      else if kind == "reject" && !ruleAgrees then
        problems := problems.push s!"{id}: the record's rule is {c.modelRule}, the draft's verdict {rejectionRules}"
      else agree := agree + 1
  return (problems, agree)

def main : IO UInt32 := do
  let manifest ← IO.FS.readFile "../tests/conformance/manifest.jsonl"
  let listed := (← IO.FS.readFile "fragment-cases.txt").splitOn "\n"
    |>.map (fun l => ofChars (l.toList.filter (!·.isWhitespace)))
    |>.filter fun l => !l.isEmpty && !l.startsWith "#"
  let mut problems : Array String := monitorProbeProblems.toArray
  let mut runCases := 0
  let mut ran := 0
  let mut acceptCases := 0
  let mut accepted := 0
  let mut times : Array (String × Nat) := #[]
  -- Each relation written, with its case, the keys of those evaluated, and
  -- how many instances of each place were evaluated.
  let mut written : Array (String × Fixture.Written) := #[]
  let mut evaluated : Array String := #[]
  let mut instances : Array (PlaceKind × Nat) := #[]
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
    let bytes := (← IO.FS.readBinFile s!"../tests/conformance/cases/{id}.wf").toList.map (·.toNat)
    match judgeRecord .source bytes with
    | .derived tree _ =>
      let c := Case.of tree
      for (_, os) in c.rels do
        for o in os do
          written := written.push (id, o.written)
          match o.written.formation with
          | .ok () => pure ()
          | .error why => problems := problems.push s!"{id} ({kind}): {o.key} is not formed: {why}"
      let started ← IO.monoMsNow
      let (o, w) :=
        if c.count == 0 then (Ending.of (Kernel.run c.code {} budget false), ({} : Watch))
        else
          let (o, w) := watchRun c
          (Ending.of o, w)
      times := times.push (s!"{id} ({o.kept})", (← IO.monoMsNow) - started)
      for (_, os) in c.rels do
        for r in os do
          if w.evaluated[r.index]?.getD false then
            evaluated := evaluated.push s!"{id} {r.key}"
          instances := instances.push (r.written.place, w.instances[r.index]?.getD 0)
      for f in w.failures do
        problems := problems.push s!"{id} ({kind}): {f}"
      if kind == "run" then
        runCases := runCases + 1
        let expected := (expect.getObjValAs? Int "exit").toOption.getD 0
        match o.value.bind Fixture.statusOf with
        | some code =>
          if code == expected then ran := ran + 1
          else problems := problems.push s!"{id} (run): exit status {code}, expected {expected}"
        | none => problems := problems.push s!"{id} (run): {o.text}, expected exit {expected}"
      else
        acceptCases := acceptCases + 1
        if o.stuck then problems := problems.push s!"{id} (accept): {o.text}"
        else accepted := accepted + 1
    | _ => problems := problems.push s!"{id} ({kind}): the syntactic stages reject it"
  IO.println (s!"runs: {ran} of {runCases} run cases end with their expected exit status; " ++
    s!"{accepted} of {acceptCases} accept cases reach no stuck stop")
  let slowest := (times.qsort fun a b => a.2 > b.2).toList.take 5
  IO.println ("runs: the slowest cases: " ++ ", ".intercalate (slowest.map fun (c, ms) => s!"{c} {ms} ms"))
  let mut never : Array String := #[]
  for (place, name) in places do
    let here := written.filter fun (_, r) => r.place == place
    let seen := here.filter fun (id, r) => evaluated.contains s!"{id} {r.key}"
    let count := (instances.filter (·.1 == place)).foldl (fun n (_, k) => n + k) 0
    IO.println (s!"relations: {name}: {here.size} written and formed, {seen.size} evaluated in a run, " ++
      s!"{count} instances evaluated")
    if seen.size == 0 then
      problems := problems.push s!"no {name} was evaluated in any run"
    for (id, r) in here do
      unless evaluated.contains s!"{id} {r.key}" do
        never := never.push s!"  {id}: {r.key}"
  IO.println s!"relations never evaluated, their function or statement not reached by the run: {never.size}"
  for n in never do
    IO.println n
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
  let overlay ← Overlay.load
  let a ← Kernel.Modules.Runs.sectionA manifest
  IO.println (s!"runs, section A: {a.roots} case roots with a graph record: {a.rejected} rejected by graph " ++
    s!"formation with their rules, {a.formed} formed with their records, {a.outside} outside; " ++
    s!"lib/std judged")
  let c ← Kernel.Modules.Runs.sectionC overlay
  IO.println (s!"runs, section C: {c.checked} module probes agree with the manifest as the draft reads it, " ++
    s!"{c.constructed} constructed probe outside the manifest")
  let (l6Problems, l6Counts) ← Kernel.CallRuns.l6Pass listed overlay
  IO.println l6Counts
  problems := problems ++ a.problems ++ c.problems ++ l6Problems
  -- Section C reports an overlay that cannot be read.
  if let .ok overlaid := overlay then
    let caseProblems := checkCases overlaid
    IO.println (s!"runs: {Probe.Cases.all.length - caseProblems.size} of {Probe.Cases.all.length} " ++
      s!"transcribed cases of chapter 12 agree with the overlay")
    problems := problems ++ caseProblems
    let cases := (manifest.splitOn "\n").filterMap fun line =>
      match Lean.Json.parse line with
      | .ok j => (j.getObjValAs? String "id").toOption.map (·, j)
      | .error _ => none
    let (ownProblems, agree) := checkOwnershipCases cases overlaid
    let transcribed := OwnFixture.cases.filter (·.id.isSome)
    IO.println s!"runs: {agree} of {transcribed.length} cases transcribed for part L4 agree with the draft's verdicts"
    problems := problems ++ ownProblems
  if problems.isEmpty then
    return 0
  -- Piped standard output is buffered and standard error is not: flushing
  -- first keeps the problems last, where .github/proof-summary.pl reads.
  (← IO.getStdout).flush
  for p in problems do
    IO.eprintln p
  IO.eprintln s!"runs: {problems.size} problems"
  return 1
