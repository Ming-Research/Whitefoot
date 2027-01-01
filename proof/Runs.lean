import Fixtures.Provisional
import Fixtures.FragmentRelations
import Fixtures.SourceStates
import Fixtures.SourcedReads
import Whitefoot.StateJudgments
import Whitefoot.ObligationProblem.Derives
import SpecText
import Cases
import Fixtures.Types
import Fixtures.OwnershipCases
import Fixtures.EntryArguments
import Fixtures.Probes
import Fixtures.RecordSites
import Whitefoot.ReadRecords.Program
import Fixtures.CallFragment
import Fixtures.CallForms
import Fixtures.Fragment.Parser
import Fixtures.ConcurrencyCases
import Whitefoot.RelayCase
import Fixtures.FirstCaseStates
import Whitefoot.RootPlaces
import Whitefoot.OverlapCase
import Whitefoot.SecondCase
import Whitefoot.ThirdCase
import Whitefoot.DescribeStatements.Common
import RunChecks.Chapter9
import RunChecks.HostRuns
import RunChecks.Ownership

/-!
`lake exe runs`, run from this directory, runs the machine of the model of
`spec/` (the modules under `Whitefoot`) on the conformance cases of the fragment (`fragment-cases.txt`). Each case's source passes the
syntactic stages of part L2 (`judgeRecord`), its derivation tree is read as
a source (`readSource`), and the machine executes the construct table's rows
(`Rows.lean`) under the provisional parameters of `Fixtures/FragmentRelations.lean`.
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

Every accept and run case runs with a second monitor, whatever relations it
writes. At every arrival of its run at a point, it decides STATE-1 for part
L8's state there, computed by the model's rules over the symbolic code of
`Fixtures/SourceStates.lean`, whose edges are those of the rows, under the
witness valuation the run gives: each parameter's version its value at the
activation's entry, each call's result the value its callee returned, each
header version its root's content at the latest arrival at the header, and
each join the input the activation took there most recently. Every root of
the state must hold in the store, at the place of the root (`placesAt` under
the case's `referent`, `referentBinding` for a source: a root that stands
for a referent where a parameter's reference pointed at the activation's
entry, or an atomic statement's binding pointed as its block was entered, any
other its binding of that name), the content the state gives its version,
and every fact whose condition holds must be true; an arrival where either
fails, or that no edge of the symbolic code gives, fails the case. An
arrival whose roots hold what they held at the arrival last decided at that
point, under the same witness, is not decided again. The monitor prints how
many cases it ran beside the accept and run cases run, failing where they
differ, how many arrivals it decided, the roots' contents it compared by the
transfer that made each version, and the facts it evaluated by STATE-2's
row. At each local invariant and loop header the walk passes, it also
checks the reads in the incoming state, with the witness of that input.

The monitor reads a case under any state setting, and its witness keeps
the content of a version with no cases (`base`) apart from the values of its
own (`own`). A root that stands for what a reference refers to has the place
`placesAt` gives it, for the states' roots and for a
relation's reads alike (`readRoots`). It follows every strand of a step
(`steppedStrand`), takes an edge's source from the activation's last arrived
point, and decides each arrival `stepArrivals` gives, so it can run the
machines of an execution it is given (`watchMachines`). The totals it gives
over each of the fragment's cases are recorded (`monitor-totals.txt`), and
the arrivals it decides must be those the machine reports in the same run.
`firstCaseProblems` decides that the first concurrent case's symbolic code is
formed at every point (`CodeFormed`) and
runs the monitor over both schedules of that case:
every arrival decided and met, the failure positions equal to those of the
independent walk of `Fixtures/FirstCaseStates.lean` on each of the fixture's
wrong codes, roots not placed by their reference refused, and the witness and
the relations' reads placed as they should be. At every step it also decides
`SymRun.others`'s condition for every other activation it holds a witness
of, ready or waiting: the step leaves what the state at that activation's
last point reads untouched (`untouchedB`) and its roots' places as they were
(`checkUntouched`). The code that keeps the root context's state root after
its atomic statement must fail that condition.

It then checks that each case part L3 lists as not probed
(`Fixtures/Types.lean`) is in the manifest.

Then it checks the module model (part L13) in two sections, and last the
transcribed cases of chapters 12 and 7 (parts L12 and L4).

- Section A judges graph formation on every case root with a `modules.wfg`
  and on the standard library, each graph record read from its bytes
  (`Fixtures/GraphReader.lean`). Each case of `graphProbes` must fail with
  its rule; every other root must form, its bound unit's records being
  exactly the case's `module.wfm` and `.wf` files. A case whose expectation
  is a list of diagnostics, and a graph the reader cannot read whose
  expected rule is lexical, grammatical or canonical, are outside.
- Section C checks each probe of `Fixtures/Probes.lean` against the manifest
  by kind and, for a rejecting probe, the exact rule. Each transcribed
  directory must have the graph records, files and records the reader reads
  from the case, and each transcribed bundle the case's file. Each
  transcribed record must be what the reader gives for the case's bytes, sites
  included (`Fixtures/RecordSites.lean`), and the records read in place of the
  transcribed ones must give the probe's verdict. The fixture choice's rule
  order must follow the specification's.
- The records of `Fixtures/ConcurrencyCases.lean` are checked against the
  same manifest. Each record must give its case's kind and the model must
  give that verdict. A rejection must name the recorded rule and agree with
  the case's rejection. A run's script must
  reach the case's exit.

The record of each case transcribed for part L4 is then checked, and the
bodies read from the case's own file are judged
(`RunChecks/Ownership.lean`), and a last pass judges every case of the
fragment by chapter 9's judgments (`RunChecks/Chapter9.lean`).

With an argument it runs the `run` cases of the whole manifest with a native
host instead (`RunChecks/HostRuns.lean`).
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

structure SectionA where
  roots : Nat := 0
  rejected : Nat := 0
  formed : Nat := 0
  outside : Nat := 0
  problems : Array String := #[]

/-- Graph formation on every case root and on the standard library. -/
def sectionA (cases : List Conformance.Case) : IO SectionA := do
  let mut a : SectionA := {}
  let ids := sorted ((← casesDir.readDir).toList.map (·.fileName))
  for id in ids do
    unless (← (casesDir / id / "modules.wfg").pathExists) do continue
    a := { a with roots := a.roots + 1 }
    let some c := cases.find? (·.id == id) | do
      a := { a with problems := a.problems.push s!"{id}: no manifest case for this graph" }
      continue
    if c.multiple then
      a := { a with outside := a.outside + 1 }
      continue
    let rule := c.rejections.headD ""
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

/-- The problems of a transcribed record against the record read from its
case's bytes. A record that keeps a `frontier` transcribes a text that has no
derivation: it is not read, and the text must indeed have none. -/
def recordProblems (id : String) (f : FileId) (written : RecordView) (text : Bytes) :
    List String × Option RecordView :=
  let named := s!"{id}: {fileKey f}"
  match ReadRecords.treeOf .source text with
  | none =>
    (if written.frontiers.isEmpty then [s!"{named}: the case's record has no derivation"] else [], none)
  | some t =>
    let read : RecordView := L3.SourceRecord.assemble (t.kids.map (ReadRecords.readItem f))
    let unread := t.kids.flatMap (ReadRecords.unreadIn f)
    let ps := (if written.frontiers.isEmpty then [] else ["the case's record has a derivation"]) ++
      (unread.map fun u => s!"the reader leaves {reprStr u} unread") ++
      Records.differences written read ++ Records.textFaults text read
    (ps.map (s!"{named}: " ++ ·), some read)

/-- The problems of a probe's transcribed records, and of the verdict on the
records read in their place. -/
def readProblems (pr : Fixtures.Probe) (p : Program) (pathOf : FileId → System.FilePath) : IO (List String) := do
  let mut ps : List String := []
  let mut records : List (FileId × RecordView) := []
  for (f, r) in p.records do
    if underStd f.1 then
      records := records ++ [(f, r)]
      continue
    let (found, read) := recordProblems pr.id f r (← Reader.readBytes (pathOf f))
    ps := ps ++ found
    records := records ++ [(f, read.getD r)]
  unless { pr with program := some { p with records } }.agrees do
    ps := ps ++ [s!"{pr.id}: the records read from the case do not give the probe's verdict"]
  return ps

/-- The problems of one probe against its case's manifest line. -/
def probeProblems (cases : List Conformance.Case) (pr : Fixtures.Probe) : IO (List String) := do
  match cases.find? (·.id == pr.id) with
  | none => return [s!"{pr.id}: the manifest has no such case"]
  | some o =>
    let mut ps : List String := []
    let rejectionRules := o.rejections
    let kindAgrees := match pr.kind with
      | .accept => o.kind == "accept" || o.kind == "run"
      | .reject => o.kind == "reject"
    unless kindAgrees do ps := ps ++ [s!"{pr.id}: the probe's kind is not the case's {o.kind}"]
    match pr.kind, pr.rule with
    | .reject, some r =>
      unless rejectionRules == [r] do
        ps := ps ++ [s!"{pr.id}: the probe rejects by {r}, the case by {rejectionRules}"]
    | .reject, none => ps := ps ++ [s!"{pr.id}: a rejecting probe names no rule"]
    | .accept, _ => pure ()
    match pr.program with
    | none => pure ()
    | some p =>
      match p.main with
      | .bundle [f] =>
        unless f.1 == [] && f.2 == s!"{pr.id}.wf" &&
            o.source == s!"tests/conformance/cases/{f.2}" do
          ps := ps ++ [s!"{pr.id}: the transcribed bundle {fileKey f} is not the case's {o.source}"]
        if ps.isEmpty then ps := ← readProblems pr p fun _ => "../" ++ o.source
      | .bundle _ => ps := ps ++ [s!"{pr.id}: a transcribed bundle of several records"]
      | .graph _ =>
        if o.source == s!"tests/conformance/cases/{pr.id}" then
          ps := ps ++ (← transcriptionProblems pr.id p)
          if ps.isEmpty then
            ps := ← readProblems pr p fun f =>
              (f.1 ++ [f.2] : List String).foldl (fun (d : System.FilePath) (n : String) => d / n)
                (casesDir / pr.id)
        else ps := ps ++ [s!"{pr.id}: the case {o.source} is not a directory"]
    return ps

structure SectionC where
  checked : Nat := 0
  constructed : Nat := 0
  problems : Array String := #[]

/-- The probes against the manifest, and the fixture
choice's rule order against the specification's. -/
def sectionC (cases : List Conformance.Case) : IO SectionC := do
  let mut c : SectionC := {}
  let rules := (parseSpec (← IO.FS.readFile "../spec/kernel-spec.md")).toList.map (·.id)
  unless isSubsequence Fixtures.ruleOrder rules do
    c := { c with problems := c.problems.push "the fixture choice's rule order is not the specification's" }
  for pr in Fixtures.probes do
    if pr.program.map Fixtures.runProbe == some .unfinished then
      c := { c with problems := c.problems.push s!"{pr.id}: unfinished entry walk at fuel {Fixtures.probeFuel}" }
    if !pr.inManifest then
      c := { c with constructed := c.constructed + 1 }
      continue
    let ps ← probeProblems cases pr
    if ps.isEmpty then c := { c with checked := c.checked + 1 }
    else c := { c with problems := c.problems ++ ps.toArray }
  if c.checked == 0 then
    c := { c with problems := c.problems.push "no module probe was checked" }
  return c

/-- Judge the declarations read from the case itself, including the fields
named in annotations and arms. Only std::process comes from the fixture. -/
def declarationProblems (cases : List Conformance.Case) : IO (List String) := do
  let mut problems := []
  for id in ["mod5-neg-private-payload-in-arm", "mod5-pos-arm-covers-private-payload",
      "mod5-neg-public-variant-without-edge", "mod5-neg-private-field-in-contract",
      "mod5-neg-private-field-in-effect-row", "mod6-neg-private-field-in-public-contract",
      "mod6-pos-private-contract-names-private-field", "mod6-neg-private-field-in-public-interface-group",
      "mod6-pos-private-interface-group-names-private-field", "ent3-pos-integer-generic-instance-facts-run"] do
    let some c := cases.find? (·.id == id) | throw (IO.userError s!"missing case {id}")
    let path : System.FilePath := "../" ++ c.source
    let bundle := c.source.endsWith ".wf"
    let file : FileId := ([], path.fileName.getD "")
    let host : Host ← if bundle then pure { dirs := [[]], files := [file] } else Reader.readTree path []
    let mut records := []
    for f in host.files do
      unless isRecordName f.2 || f.2 == "modules.wfg" do continue
      let k := if f.2 == "modules.wfg" then RecordKind.graph else .source
      let bs ← Reader.readBytes (if bundle then path else Reader.hostPath path [] f)
      let some tree := ReadRecords.treeOf k bs | throw (IO.userError s!"{id}: cannot read {fileKey f}")
      if k == .source && !(tree.kids.flatMap (ReadRecords.unreadIn f)).isEmpty then
        problems := problems ++ [s!"{id}: unread source in {fileKey f}"]
      records := records ++ [(f, k, bs)]
    let src : SourceProgram :=
      { host, records, stdRoot := Reader.stdDir, main := if bundle then .bundle [file] else .graph [] }
    let p := ReadRecords.readProgram src
    let program ← if bundle then pure (Fixtures.bundleProgram file (p.view file)) else do
      let some (_, g) := p.graphs.head? | throw (IO.userError s!"{id}: missing graph")
      pure (Fixtures.moduleProgram host.dirs host.files g p.records)
    let verdict := Fixtures.runProbe program
    let agrees := match verdict with
      | .accept => c.kind != "reject"
      | .reject r => c.rejections == [r.rule]
      | _ => false
    unless agrees do
      problems := problems ++ [s!"{id}: expected {c.kind} {c.rejections}, got {reprStr verdict}"]
  return problems

end Kernel.Modules.Runs

open Kernel

/-- The steps a case may take. No case that ends takes 100; one loops without
end and takes them all, each repeating an arrival decided before. -/
def budget : Nat := 10000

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
the manifest, if any. -/
def caseProblem (c : Probe.Cases.Case) (o : Conformance.Case) : Option String :=
  let rejectionRules := o.rejections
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
      if r.rule != c.rule then some s!"the model rejects with {r.rule}, the record says {c.rule}"
      else if rejectionRules == [c.rule] then none
      else some s!"the record rejects by {c.rule}, the case by {rejectionRules}"
    | .accept, .accept => none
    | .run, .exit code =>
      match o.exit with
      | none => some "the case gives no exit status"
      | some e => if code == some e then none else some s!"the run ends with {code}, the case's exit is {e}"
    | _, .reject r => some s!"the model rejects with {r.rule} at {r.location}: {r.payload}"
    | _, _ => some s!"the model's verdict is not a {o.kind}"

/-- The problems of the transcribed cases of chapter 12 against the manifest,
each a line. -/
def checkCases (cases : List Conformance.Case) : Array String :=
  Probe.Cases.all.toArray.filterMap fun c =>
    let problem := match cases.find? (·.id == c.id) with
      | none => some "the manifest has no such case"
      | some o => caseProblem c o
    problem.map fun p => s!"{c.id} (Fixtures/ConcurrencyCases.lean): {p}"

/-- What the checks read of a run's outcome: the value it ended with, whether
a strand stopped stuck, how it ended, and the outcome as a report describes
it. -/
structure Ending where
  value : Option (List Held)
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
  owed : List ScopedRead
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
  { index, written := w, key := w.key, stated, reads, owed := (stated.map Stated.owedSelections).getD [] }

/-- A point the state monitor decides STATE-1 at: its number among the
case's points with a state, its state, and the roots the state gives a
version. -/
structure StateTarget (σ : StateSetting) where
  index : Nat
  state : State σ
  roots : List String

/-- A group of reads made on one edge under the same witness: each state the
relations are read in, with the names they read, the reads they owe and the
read at each occurrence. Its
cache key is separate from the destination's: different inputs to a header
can give the same header state. -/
structure ReadBatch (σ : StateSetting) where
  index : Nat
  roots : List String
  checks : List (State σ × List String × List Term × List ReadUse)

/-- The reads of a list of read sites, each in the state at the end of the
edge that reaches it, numbered `i` for the witness's cache. -/
def prepareReads {σ : StateSetting} (states : Std.HashMap SPt (State σ)) (i : Nat)
    (sites : List (ReadSite σ)) : Except String (ReadBatch σ) := do
  let checks ← sites.mapM fun site => do
    let (p, acts) := site.input
    let some st := states[p]? | throw s!"{p.fn} at {p.pos}: no state before an invariant"
    let st := st.applyAll acts
    return (st, (site.clauses.flatMap Stated.names).eraseDups, st.readsFor site.clauses,
      site.clauses.flatMap Stated.readUses)
  return { index := i, roots := (checks.flatMap fun (st, _) => st.roots.map (·.1)).eraseDups, checks }

/-- An edge's arrival as the monitor reads it, with its read batches: those
before the header's own values change, and those after. -/
structure MonitorEdge (σ : StateSetting) where
  arrival : Arrive σ
  reads : Except String (ReadBatch σ)
  afterHeader : Except String (ReadBatch σ)

/-- An edge as the state monitor reads it: how an arrival over it may set
the witness, and the point it arrives at. -/
structure Hop (σ : StateSetting) where
  /-- The edge, where one alone goes from its point to the point it arrives
  at (`edgesTogether`). -/
  edge : Option (MonitorEdge σ)
  /-- The states the edge's point opens, with their bindings
  (`SrcCode.opens`). -/
  opens : List (String × String)
  target : Option (StateTarget σ)

/-- What the monitor knows of a case before it runs: its code, its
functions, each function's relations, and part L8's state at each point of
its symbolic code with how an arrival over each edge sets the activation's
valuation (`Fixtures/SourceStates.lean`). The state is read under any state
setting `σ`; the fragment's has no references, the first case's has. The
relations are the fragment's (`Owed`): a case that writes none, as the first
case, has none. `referent` names, for a root that stands for what a reference
of the activation refers to, the binding that holds the reference
(`placesAt`). `past` gives what STATE-1 reads of a trace, `keepsTrace` says
whether a run has to keep its trace for it, and `history` is what it gives at
the machine the monitor observes (`Case.seenAt`). -/
structure Case (σ : StateSetting) where
  code : SourceCode
  fns : List Fixture.FnInfo
  rels : List (String × List Owed)
  count : Nat
  referent : String → Option String
  past : Array Event → σ.History
  keepsTrace : Bool
  history : σ.History
  targets : Std.HashMap SPt (StateTarget σ)
  hops : Std.HashMap (SourcePt × SourcePt) (Hop σ)
  /-- The reads before each function's first point. -/
  entryReads : List (String × Except String (ReadBatch σ))
  /-- What fails of the formation of the symbolic code and its states
  (`CodeFormed`), with each pair of points more than one edge joins
  (`edgesTogether`), each input a header's summary does not describe,
  and the number of points decided. -/
  premises : Unit → List String × Nat
  /-- Headers judged at formation and those with rebound reference summaries. -/
  formedHeaders : Nat × Nat
  /-- The headers whose lists of writes the premises judged, each with one of
  its next-header inputs. -/
  headers : Nat
  listings : Nat
  /-- Each invariant's relation that acceptance refuses as not formed in the
  state it is read in (`formationRejections`), and how many it judged. -/
  formation : Unit → List String × Nat

/-- Each pair of points between which a symbolic code does not have exactly
one edge. A join knows its input by the point an arrival comes from
(`arrivalStep`), so no two edges may leave one point for one point, whether a
run takes them or not; `joinInputs_distinct` proves it of a source's joins. -/
def edgesTogether {σ : StateSetting} (sym : SrcCode σ) : List String :=
  sym.arrivals.filterMap fun ((s, d), xs) =>
    if xs.length == 1 then none
    else some (s!"{d.fn}: {xs.length} edges of the symbolic code go from {s.pos}, phase {s.phase}, " ++
      s!"to {d.pos}, phase {d.phase}")

/-- Whether an act uses a place with a payload step. -/
def payloadUsed {σ : StateSetting} (a : Act σ) : Bool :=
  a.place?.any fun p => p.path.any SStep.ofPayload

/-- A case from the symbolic code of its source: each point's state by the
model's rules under `derives`, numbered, and each edge with the point it
arrives at. -/
def Case.ofSym {σ : StateSetting} (code : SourceCode) (sym : SrcCode σ)
    (derives : State σ → Obligation → Bool) (referent : String → Option String)
    (past : Array Event → σ.History) (keepsTrace : Bool) (fns : List Fixture.FnInfo) (rels : List (String × List Owed)) (count : Nat) : Case σ :=
  let states : Std.HashMap SPt (State σ) := (statesOf sym derives).foldl (fun m (q, st) => m.insert q st) {}
  let targets : Std.HashMap SPt (StateTarget σ) :=
    states.toList.zipIdx.foldl (fun m ((q, st), i) =>
      m.insert q { index := i, state := st, roots := st.roots.map (·.1) }) {}
  let entryReads := sym.entryReads.zipIdx.map fun ((fn, sites), i) =>
    (fn, prepareReads states (targets.size + i) sites)
  let start := targets.size + entryReads.length
  let (_, hops) := sym.arrivals.foldl (fun (i, (m : Std.HashMap (SourcePt × SourcePt) (Hop σ))) ((s, d), xs) =>
    let cands := xs.zipIdx.map fun (x, k) =>
      ({ arrival := x, reads := prepareReads states (i + 2 * k) x.reads,
         afterHeader := prepareReads states (i + 2 * k + 1) x.afterHeader } : MonitorEdge σ)
    let edge := match cands with
      | [e] => some e
      | _ => none
    (i + 2 * xs.length, m.insert (s, d) { edge, opens := sym.opens s, target := targets[SPt.of d]? })) (start, {})
  { code, fns, rels, count, referent, past, keepsTrace, history := past #[], targets, hops, entryReads,
    premises := fun _ =>
      let (ps, points) := sym.premiseProblems derives fun q => states[q]?
      let payloads := if sym.table.any (fun (_, i) => match i with
          | .entry _ => false
          | .step _ acts | .header _ acts _ | .invariant _ acts _ _ => acts.any payloadUsed
          | .join _ _ inputs => inputs.any fun x => x.2.any payloadUsed
          | .continuation _ before _ after => before.any payloadUsed || after.any payloadUsed)
        then (payloadRejections sym derives).map fun r => s!"{r.point.fn} at {r.point.pos}, phase {r.point.phase}: a payload step's variant is not derived"
        else []
      (edgesTogether sym ++ payloads ++ ps ++ Fixture.summaryGaps sym (fun q => states[q]?) ++
        (if ps.isEmpty then [] else Fixture.listGaps sym (fun q => states[q]?)), points)
    formedHeaders :=
      let each := sym.table.filterMap fun (q, i) => match i with
        | .header e _ h => if sym.order.contains q && states.contains e then some h else none
        | _ => none
      (each.length, (each.filter (!·.summaries.isEmpty)).length)
    headers := (sym.nexts.filter fun e => !e.2.isEmpty).length
    listings := (sym.nexts.map (·.2.length)).sum
    formation := fun _ =>
      let sites := sym.invariantSites derives fun q => states[q]?
      ((unformedAt sites code.source.namesAt).map fun r =>
        let why := match r.fault with
          | .unformed f => s!"condition {f.condition}, {f.form}"
          | .shadowing x => s!"the bound variable {x} shadows a name in scope"
          | .repeated x => s!"the bound variable {x} is declared twice in its clause"
          | _ => "it has no state"
        s!"{r.point.fn} at {r.point.pos}: {why}",
        sites.foldl (fun n (_, _, _, ss) => n + ss.length) 0) }

/-- The case with the history of machine `m`'s trace. -/
def Case.seenAt {P : Type} {σ : StateSetting} (c : Case σ) (m : Machine P) : Case σ :=
  { c with history := c.past m.trace }

/-- Prepare a case's relations and states from its derivation tree, with the
struct and enum types it declares where it is given them. -/
def Case.of (tree : Tree) (d : Fixture.TypeDecls := {}) : Case (Fixture.sourceStateSettingOf d) :=
  let src := readSource tree
  let fns := Fixture.fnInfos tree src d
  let written := fns.flatMap Fixture.fnRelations
  let owed := written.zipIdx.map fun (w, i) => prepare i w
  Case.ofSym (Fixture.codeOf src) (Fixture.srcCode src fns d) Fixture.srcDerives referentBinding (fun _ => ()) false
    fns (fns.map fun f => (f.fn.name, owed.filter (·.written.fn.fn.name == f.fn.name))) owed.length

/-- A point of a watched program, with what the walk to it passed. -/
abbrev WPt := SourcePt × List Passed

private def directRow (code : SourceCode) (pt : SourcePt) (act : ActId) : Row WPt :=
  sourceRowWith Prod.mk code.params code.source code.memo.info pt act

/-- Each stored row belongs to the full source point and the initial
activation of this code. Execution still reads the current store. -/
private abbrev PreparedRows (code : SourceCode) :=
  Std.DHashMap SourcePt (fun pt => { r : Row WPt // r = directRow code pt ([], 0) })

/-- A case's code as the monitor runs it: every destination carries what
the walk to it passed, including loop headers and invariant statements. -/
structure Watched where
  code : SourceCode
  rows : PreparedRows code

private def Watched.selectRow (c : Watched) (pt : SourcePt) (act : ActId) :
    { r : Row WPt // r = directRow c.code pt act } :=
  if h : act = ([], 0) then
    match c.rows.get? pt with
    | some row => ⟨row.val, by simpa only [h] using row.property⟩
    | none => ⟨directRow c.code pt act, rfl⟩
  else ⟨directRow c.code pt act, rfl⟩

instance : Code Watched WPt where
  entry c :=
    match c.code.source.fn? "main" with
    | some f => entryWith f
    | none => ({ fn := "main", pos := [] }, [])
  rowAt c pt act := (c.selectRow pt.1 act).val

theorem Watched.rowAt_eq_direct (c : Watched) (pt : WPt) (act : ActId) :
    Code.rowAt c pt act = sourceRowWith Prod.mk c.code.params c.code.source c.code.memo.info pt.1 act :=
  (c.selectRow pt.1 act).property

private def preparedRows {σ : StateSetting} (c : Case σ) : PreparedRows c.code :=
  c.hops.toList.foldl (init := ({} : PreparedRows c.code)) fun rows edge =>
    let pt := edge.1.1
    if rows.contains pt then rows
    else rows.insert pt ⟨directRow c.code pt ([], 0), rfl⟩

/-- One activation's witness valuation of STATE-1, as its run gives it: the
point it last arrived at, the content of each version with no cases that an
edge it took made, apart from the parameters' versions at entry (`base`), the
value of each value of its own (each call result, and each header version's
content in the current iteration), the input each join took most recently, a
generation that changes with them, and, for each point by its number, the
roots' contents and generation of the last arrival decided there. -/
structure Witness where
  last : SourcePt
  base : List (String × Owned) := []
  own : List (String × Held) := []
  took : List (String × Nat) := []
  opened : List (String × Place) := []
  gen : Nat := 0
  seen : Std.HashMap Nat (List (Option Held) × Nat) := {}

/-- What the state monitor of one run keeps: each activation's witness, how
many arrivals it decided, how many repeated an arrival decided before, the
roots' contents it compared by the transfer that made each version, the
facts it evaluated by STATE-2's row, and each arrival not covered. -/
structure Cover where
  acts : List (ActId × Witness) := []
  arrivals : Nat := 0
  again : Nat := 0
  contents : List (String × Nat) := []
  facts : List (FactSource × Nat) := []
  /-- How many forms the joins carry were decided (`checkCarried`). -/
  carried : Nat := 0
  /-- How many reads through a reference were compared with what the state
  records of it (`checkReads`). -/
  sources : Nat := 0
  failures : Array String := #[]
  /-- How many times another source's step was decided to leave an
  activation's state untouched (`checkUntouched`), how many of those while
  the activation's strand waited at a join, and each that it did not. -/
  untouched : Nat := 0
  untouchedJoining : Nat := 0
  touched : Array String := #[]
  /-- How many arrivals had each version follow the store (`versionsFollow`),
  and each that did not. -/
  followed : Nat := 0
  drifted : Array String := #[]

/-- A count raised by one. -/
def bump {α : Type} [BEq α] (xs : List (α × Nat)) (k : α) : List (α × Nat) :=
  if xs.any (·.1 == k) then xs.map fun (a, n) => if a == k then (a, n + 1) else (a, n) else xs ++ [(k, 1)]

/-- Counts added, key by key. -/
def addCounts {α : Type} [BEq α] (acc xs : List (α × Nat)) : List (α × Nat) :=
  xs.foldl (fun acc (k, n) =>
    if acc.any (·.1 == k) then acc.map fun (a, m) => if a == k then (a, m + n) else (a, m)
    else acc ++ [(k, n)]) acc

/-- The witness with the content of a version with no cases (`isBase`) or a
value of its own set, a new generation where it changes. A root that holds
nothing leaves the version with no content, so what it held before is
dropped. -/
def Witness.set (w : Witness) (isBase : Bool) (x : String) (h : Option Held) : Witness :=
  if isBase then
    let held : Option Owned := match h with
      | some (.owned o) => some o
      | _ => none
    match held, w.base.lookup x with
    | some o, some o' =>
      if (Held.owned o').same (.owned o) then w
      else { w with base := (x, o) :: w.base.filter (·.1 != x), gen := w.gen + 1 }
    | some o, none => { w with base := (x, o) :: w.base, gen := w.gen + 1 }
    | none, some _ => { w with base := w.base.filter (·.1 != x), gen := w.gen + 1 }
    | none, none => w
  else
    match h, w.own.lookup x with
    | some h, some h' =>
      if h'.same h then w else { w with own := (x, h) :: w.own.filter (·.1 != x), gen := w.gen + 1 }
    | some h, none => { w with own := (x, h) :: w.own, gen := w.gen + 1 }
    | none, some _ => { w with own := w.own.filter (·.1 != x), gen := w.gen + 1 }
    | none, none => w

/-- The witness with a value of its own set, a new generation where it
changes; a value that is not there leaves it as it was. -/
def Witness.setOwn (w : Witness) (x : String) : Option Held → Witness
  | none => w
  | some h => w.set false x (some h)

/-- The witness with a join's input taken. -/
def Witness.setTook (w : Witness) (j : String) (i : Nat) : Witness :=
  if w.took.lookup j == some i then w
  else { w with took := (j, i) :: w.took.filter (·.1 != j), gen := w.gen + 1 }

/-- An activation's witness taken out of the list, and the others. -/
def takeWitness (act : ActId) : List (ActId × Witness) → Option Witness × List (ActId × Witness)
  | [] => (none, [])
  | (a, w) :: rest => if a == act then (some w, rest) else (rest.lookup act, (a, w) :: rest.filter (·.1 != act))

/-- Whether the roots of an activation, `held` giving what each holds, hold
these contents. -/
def sameRoots (held : String → Option Held) : List String → List (Option Held) → Bool
  | [], [] => true
  | r :: rs, k :: ks => sameHeld (held r) k && sameRoots held rs ks
  | _, _ => false

/-- A failure of the state monitor, kept while fewer than 20 are. -/
def Cover.fail (cv : Cover) (why : String) : Cover :=
  if cv.failures.size ≥ 20 then cv else { cv with failures := cv.failures.push why }

/-- What each root of an activation holds in `store`, placed as `atPoint`
places it. -/
def Witness.holds {σ : StateSetting} (w : Witness) (c : Case σ) (act : ActId) (store entry : Store) : String → Option Held :=
  rootHeldBy c.referent entry store (placesAt entry w.opened act c.referent) act

/-- The witness after an arrival in `store` from a point that opens the states
`pairs` lists (`openedAfter`), a new generation where one opens. -/
def Witness.enter (w : Witness) (store : Store) (act : ActId) (pairs : List (String × String)) : Witness :=
  if pairs.isEmpty then w
  else { w with opened := openedAfter store act pairs w.opened, gen := w.gen + 1 }

/-- One activation's arrival and valuation at a point on its walk: its
roots placed where `placesAt` puts them, a reference parameter's referent
where the reference pointed at the activation's entry and an atomic
statement's state where its binding pointed as the block was entered, the
parameters' versions at entry read from the entry store, a run a parameter received among them, and the other versions
with no cases from the witness. -/
def Witness.atPoint {σ : StateSetting} (w : Witness) (c : Case σ) (act : ActId) (dst : SourcePt)
    (store entry : Store) : ArrivalAt σ × SValuation :=
  let fn := c.code.source.fn? dst.fn
  let params := (fn.map (·.params)).getD []
  let refParams := (fn.map (·.refParams)).getD []
  let base : String → Option Owned := fun x =>
    match entryBaseOf entry act params refParams x with
    | some o => some o
    | none => w.base.lookup x
  let a : ArrivalAt σ :=
    { store, entry, history := c.history, place := placesAt entry w.opened act c.referent,
      took := fun j => w.took.lookup j }
  let own : String → Option Held := fun x =>
    match w.own.lookup x with
    | some h => some h
    | none => entryRunOf entry act refParams x
  let v : SValuation := { base, own, took := a.took, place := a.place }
  (a, v)

/-- Check both the store reads of `valuesFor` and the frame reads owed by
the relations read on the way to a point, each in the state it is read in,
under the witness of that input: the names it reads are no constant's, hold
values at the arrival, and their reads reach what the point frame holds; each
read is available there, each reference read through holds what the state
records of it (`FrameSources`), and the two stores hold the named constants as
the setting folds them (`ConstantsInStore`). The reads whose reference was
compared with the state's record are counted. -/
def checkReads {σ : StateSetting} (c : Case σ) (cv : Cover) (act : ActId) (dst : SourcePt) (w : Witness)
    (store entry : Store) (batch : Except String (ReadBatch σ)) : Cover × Witness :=
  match batch with
  | .error msg => (cv.fail msg, w)
  | .ok b =>
    if b.checks.isEmpty then (cv, w)
    else
      let held := w.holds c act store entry
      if (w.seen[b.index]?).any (fun (k, g) => g == w.gen && sameRoots held b.roots k) && !c.keepsTrace then (cv, w)
      else
        let (a, v) := w.atPoint c act dst store entry
        let cv := if SourcedReads.constantsFold σ.toRelSetting entry store then cv
          else cv.fail s!"{dst.fn} at {dst.pos}: the stores do not hold the named constants as folded"
        let cv := b.checks.foldl (fun cv (st, xs, ts, us) =>
          let cv := if st.bindingsApart xs then cv
            else cv.fail s!"{dst.fn} at {dst.pos}: binding shadows a constant among {xs}"
          let cv := if heldAt σ st a xs then cv
            else cv.fail s!"{dst.fn} at {dst.pos}: heldAt failed on the way to the point for {xs}"
          let f := pointFrame σ st v a
          let cv := if frameReads σ f ts then cv
            else cv.fail s!"{dst.fn} at {dst.pos}: frameReads failed on the way to the point for {xs}"
          let cv := if SourcedReads.formalsPlaced st v then cv
            else cv.fail s!"{dst.fn} at {dst.pos}: a formal's referent has no place on the way to the point"
          let cv := { cv with sources := cv.sources + (us.filter fun u => (SourcedReads.recorded st u).isSome).length }
          let bad := SourcedReads.unsourced σ st v f us
          if bad.isEmpty then cv
          else cv.fail (s!"{dst.fn} at {dst.pos}: a read has no source on the way to the point: " ++
            ", ".intercalate (bad.map (·.root)))) cv
        let key := b.roots.map held
        (cv, { w with seen := w.seen.insert b.index (key, w.gen) })

/-- The fragment has no named constants. This discharges constant
preservation even on repeated arrivals, for any two stores. -/
theorem fragment_constants_kept (s t : Store) :
    ConstantsKept Fixture.sourceStateSetting.toRelSetting s t := by
  intro x ty k h
  change (none : Option (Whitefoot.Ty × Option Int)) = some (ty, k) at h
  contradiction

/-- Decide STATE-1 at an arrival of an activation at a point, under the
witness valuation, unless the last arrival decided there had the same
roots' contents and the same witness, which tells nothing of a history the
state reads. -/
def coverAt {σ : StateSetting} (c : Case σ) (cv : Cover) (act : ActId) (dst : SourcePt)
    (target : Option (StateTarget σ)) (w : Witness) (store entry : Store) : Cover × Witness :=
  let cv := { cv with arrivals := cv.arrivals + 1 }
  match target with
  | none => (cv.fail s!"{dst.fn} at {dst.pos}, phase {dst.phase}: the machine arrives at a point with no state", w)
  | some t =>
    let again := match w.seen[t.index]? with
      | some (k, g) => g == w.gen && sameRoots (w.holds c act store entry) t.roots k
      | none => false
    if again && !c.keepsTrace then ({ cv with again := cv.again + 1 }, w)
    else
      let (a, v) := w.atPoint c act dst store entry
      let cv :=
        if versionsFollow σ t.state v a then { cv with followed := cv.followed + 1 }
        else { cv with drifted := cv.drifted.push s!"{dst.fn} at {dst.pos}, phase {dst.phase}" }
      let r := checkCovers σ t.state a v (Fixture.kindOf t.state)
      let cv := { cv with contents := r.contents.foldl bump cv.contents, facts := r.facts.foldl bump cv.facts }
      let cv := { cv with carried := cv.carried + t.state.carried.length }
      -- The carried forms come first: a false one makes later facts false, and
      -- only the first failures are kept.
      let cv := (checkCarried σ t.state a v ++ r.problems).foldl (fun cv why => cv.fail s!"{dst.fn} at {dst.pos}, phase {dst.phase}: {why}") cv
      let key := t.roots.map (w.holds c act store entry)
      (cv, { w with seen := w.seen.insert t.index (key, w.gen) })

/-- An arrival of an activation at a point: from its function's entry
(`src` none), over a transfer from `src`, or at the continuation of the
call it made at `src`, whose callee returned `result`. The edge sets the
witness: the join input it is, the header versions' contents in this
iteration, and the call's result; each value it makes is set in the table
its kind in the state it reaches names, a version with no cases in `base`,
any other in `own`, from the root that holds it, which `placesAt` places. The
states an atomic statement opens at `src` are placed first. -/
def arriveAt {σ : StateSetting} (c : Case σ) (cv : Cover) (act : ActId) (src : Option SourcePt) (dst : SourcePt)
    (result : Option Held) (store entry : Store) : Cover :=
  let (prior, others) := takeWitness act cv.acts
  let cv := { cv with acts := others }
  let w : Witness := match src, prior with
    | some _, some w => w
    | _, _ => { last := dst }
  let (cv, w, target) : Cover × Witness × Option (StateTarget σ) :=
    match src with
    | none =>
      let (cv, w) := match c.entryReads.lookup dst.fn with
        | some b => checkReads c cv act dst w store entry b
        | none => (cv.fail s!"{dst.fn}: no entry reads", w)
      (cv, w, c.targets[SPt.of dst]?)
    | some p =>
      match c.hops[(p, dst)]? with
      | none =>
        (cv.fail s!"{dst.fn} at {dst.pos}, phase {dst.phase}: no edge of the symbolic code from {p.pos}, phase {p.phase}", w,
          c.targets[SPt.of dst]?)
      | some hop =>
        match hop.edge with
        | none =>
          (cv.fail s!"{dst.fn} at {dst.pos}, phase {dst.phase}: not one edge of the symbolic code from {p.pos}, phase {p.phase}", w,
            hop.target)
        | some e =>
          let x := e.arrival
          let w := w.enter store act hop.opens
          let isBase := fun (n : String) =>
            match hop.target.bind (fun (t : StateTarget σ) => t.state.node? n) with
            | some ⟨_, .ver .base, _⟩ => true
            | _ => false
          -- The call's result and the values the edge makes hold before the
          -- relations on the way are read; the header's own values only after
          -- its batch, read in the state at the end of the incoming edge, which
          -- also gives its summaries their references; and
          -- the join's input once every read on the way is made.
          let (edgeOwns, headerOwns) := match x.headerStart with
            | some i => (x.owns.take i, x.owns.drop i)
            | none => (x.owns, [])
          let w := match x.result with
            | some n => w.setOwn n result
            | none => w
          let setOwn : Witness → String × String → Witness := fun w (n, r) =>
            w.set (isBase n) n (w.holds c act store entry r)
          let state : SPt → Option (State σ) := fun p => c.targets[p]?.map (·.state)
          let w := x.formed.foldl (fun (w : Witness) run =>
            w.set false run.name (run.held state (w.atPoint c act dst store entry).2 store)) w
          let w := (edgeOwns ++ writtenRoots state x).foldl setOwn w
          let (cv, w) := checkReads c cv act dst w store entry e.reads
          -- One case has ten million arrivals: only an edge into a header that
          -- has summaries reads the arrival for them.
          let summarized := x.passes.any fun (h, _) => !h.summaries.isEmpty
          let passed := if summarized then
              let (a, v) := w.atPoint c act dst store entry
              x.summaryValues state a v
            else []
          let w := headerOwns.foldl setOwn w
          let w := passed.foldl (fun (w : Witness) (n, h) => w.set false n h) w
          let (cv, w) := checkReads c cv act dst w store entry e.afterHeader
          let w := match x.join with
            | some (j, i) => w.setTook j i
            | none => w
          let cv := if summarized then
              let (a, v) := w.atPoint c act dst store entry
              if x.summariesHold state a v then cv
              else cv.fail s!"{dst.fn} at {dst.pos}, phase {dst.phase}: a header's summary does not hold"
            else cv
          (cv, w, hop.target)
  let (cv, w) := coverAt c cv act dst target w store entry
  { cv with acts := (act, { w with last := dst }) :: cv.acts }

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
  /-- The state monitor's record. -/
  cover : Cover := {}
  /-- How many arrivals the machine itself reports in the run so far: those
  of the start (`startArrivals`) and of each step (`stepArrivals`). The state
  monitor decides STATE-1 at every one, so `cover.arrivals` equals it. -/
  seen : Nat := 0

/-- A held value, as a report shows it. -/
def showHeld : Held → String
  | .owned (.int _ _ z) => toString z
  | .owned (.agg _ t ps) => s!"an aggregate with tag {t} and {ps.length} parts"
  | .owned _ => "a value"
  | .ref .. => "a reference"
  | .range .. => "a range reference"

/-- The roots an activation's relation reads, each read named by a source
name, a root and its type, with whether it is a parameter, in the store
`storeOf` gives that kind. A root is placed by `placesAt`: the binding of its
name, or, for a root that stands for what a reference of the activation
refers to (`referent` names the binding that holds the reference), where that
reference pointed in the store `entry`. The fragment's relations are written
in no atomic statement, so no state is open. An entry's `root` is the root of that place; a place below
a root loses its path there. -/
def readRoots (referent : String → Option String) (storeOf : Bool → Store) (entry : Store) (act : ActId)
    (reads : List (String × String × Whitefoot.Ty × Bool)) : List (RootEntry Fixture.fragmentSetting) :=
  reads.filterMap fun (x, b, ty, param) =>
    let store := storeOf param
    (placesAt entry [] act referent b).bind fun p =>
      (store.get? p).map fun h => { name := x, root := p.root, held := h, ty }

/-- The roots a relation reads in an activation, each in the store its
place's row reads it in (`PlaceKind.storeOf`): a parameter at its value at
the activation's entry, any other binding at its value at the point. -/
def rootsOf (o : Owed) (referent : String → Option String) (act : ActId) (entry now : Store) :
    List (RootEntry Fixture.fragmentSetting) :=
  readRoots referent (fun param => o.written.place.storeOf (if param then .parameter else .live) entry now) entry act
    o.reads

/-- Evaluate one owed instance, with these roots besides the bindings it
reads. -/
def judge (w : Watch) (o : Owed) (referent : String → Option String) (act : ActId) (entry now : Store)
    (extra : List (RootEntry Fixture.fragmentSetting)) : Watch :=
  let w := { w with evaluated := w.evaluated.modify o.index fun _ => true,
                    instances := w.instances.modify o.index (· + 1) }
  let roots := extra ++ rootsOf o referent act entry now
  let fr : RelFrame Fixture.fragmentSetting := { entry, now, history := (), roots }
  let failed := fun (why : String) =>
    if w.failures.size ≥ 20 then w
    else
      let values := ", ".intercalate (roots.map fun e => s!"{e.name} = {showHeld e.held}")
      { w with failures := w.failures.push s!"{o.key}: {why}, with {values}" }
  match o.stated with
  | none => failed "not a relation of part L7"
  | some st =>
    if o.written.place == PlaceKind.postcondition && !frameReads Fixture.sourceStateSetting fr st.rootReads then
      failed "a postcondition reads a root with no value"
    else if !(o.owed.all fun r => decideDefinedFrom Fixture.fragmentSetting r.term fr r.binders) then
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
def judgeAll {σ : StateSetting} (c : Case σ) (w : Watch) (fn : String) (place : PlaceKind) (pos : SPos)
    (act : ActId) (entry now : Store) (extra : List (RootEntry Fixture.fragmentSetting) := []) : Watch :=
  ((List.lookup fn c.rels).getD []).foldl (fun w o =>
    if o.written.place == place && o.written.pos == pos then judge w o c.referent act entry now extra else w) w

/-- Evaluate what a transfer passed, in the state where it lands: each
header's invariants and each invariant statement. -/
def passes {σ : StateSetting} (c : Case σ) (act : ActId) (fn : String) (passed : List Passed) (now : Store) (w : Watch) : Watch :=
  if passed.isEmpty then w
  else
    let entry := (List.lookup act w.entries).getD now
    passed.foldl (fun w x =>
      match x with
      | .header q => judgeAll c w fn .headerInvariant q act entry now
      | .invariant q => judgeAll c w fn .localInvariant q act entry now) w

/-- At a return from the running frame `f`, evaluate its function's
postconditions over the store its return row leaves, before the activation's
bindings go, with its parameters at entry and its result binder holding the
returned value; then the activation's entry store is no longer kept. -/
def returned {σ : StateSetting} (c : Case σ) (st : Kernel.Strand WPt) (f : Kernel.Frame WPt) (store : Store) (w : Watch) :
    Watch :=
  let fn := f.point.1.fn
  let entry := List.lookup f.act w.entries
  let w := { w with entries := w.entries.filter (·.1 != f.act) }
  match execRow st.reach (directRow c.code f.point.1 f.act) store [] with
  | .ok atExit _ (.ret hs) =>
    let result : List (RootEntry Fixture.fragmentSetting) :=
      match hs, (c.fns.find? (·.fn.name == fn)).map (·.results) with
      | [h], some [(x, ty)] => [{ name := x, root := .binding f.act "%exit", held := .owned h, ty }]
      | _, _ => []
    judgeAll c w fn .postcondition [] f.act (entry.getD atExit) atExit result
  | _ => w

/-- What a returning frame's row returns, as the state holds a call's results:
one value, or a list's values as the fields of one (`packResults`). -/
def returnValue {σ : StateSetting} (c : Case σ) (st : Kernel.Strand WPt) (f : Kernel.Frame WPt) (store : Store) : Option Held :=
  match execRow st.reach (directRow c.code f.point.1 f.act) store [] with
  | .ok _ _ (.ret hs) => some (.owned (packResults hs))
  | _ => none

/-- The state monitor's record after an arrival. -/
def Watch.arrive {σ : StateSetting} (w : Watch) (c : Case σ) (act : ActId) (src : Option SourcePt) (dst : SourcePt)
    (result : Option Held) (store : Store) : Watch :=
  let entry := (List.lookup act w.entries).getD store
  { w with cover := arriveAt c w.cover act src dst result store entry }

/-- The arrival of a strand's start or of an activation's entry, in the store
`m'` has: its entry store is kept, the function's requirements and what the
walk to its first point passes are owed, and the state monitor decides
STATE-1 at the arrival from the function's entry. -/
def enterAt {σ : StateSetting} (c : Case σ) (g : Kernel.Frame WPt) (store : Store) (w : Watch) : Watch :=
  let w := { w with entries := (g.act, store) :: w.entries }
  let w := judgeAll c w g.point.1.fn .requirement [] g.act store store
  let w := passes c g.act g.point.1.fn g.point.2 store w
  w.arrive c g.act none g.point.1 none store

/-- The monitor's record at an execution's start: what each strand's first
arrival owes, and STATE-1 decided there. -/
def startWatch {σ : StateSetting} (c : Case σ) (m : Machine WPt) (w : Watch) : Watch :=
  let c := c.seenAt m
  let arrivals := startArrivals m
  arrivals.foldl (init := { w with seen := w.seen + arrivals.length }) fun w a => enterAt c a.frame m.store w

/-- The strand that took the step from `m` to `m'`, in `m` and in `m'`: the
one strand of the fragment's runs, or the strand whose step count the step
raised. -/
def steppedStrand (m m' : Machine WPt) : Option (Kernel.Strand WPt × Kernel.Strand WPt) :=
  match m.strands, m'.strands with
  | [st], [st'] => some (st, st')
  | _, _ =>
    m'.strands.findSome? fun st' =>
      (m.strand? st'.id).bind fun st => if st.steps == st'.steps then none else some (st, st')

/-- The activations on the frames of the strands a step from `m` to `m'`
concerns: the strand that stepped (`steppedStrand`), and a strand whose
outcome the host produced in it. -/
def concernedActs (m m' : Machine WPt) : List ActId :=
  let stepped := match steppedStrand m m' with
    | some (st, st') => (st.frames ++ st'.frames).map (·.act)
    | none => []
  let produced := m'.strands.flatMap fun st' =>
    match st'.mode, (m.strand? st'.id).map (·.mode) with
    | .host _ _ _ _ (some _), some (.host _ _ _ _ none) => st'.frames.map (·.act)
    | _, _ => []
  stepped ++ produced

/-- Decide, for every activation the monitor holds a witness of that is on
no frame of the strands the step from `m` to `m'` concerns, that the step
leaves what the state at its last point reads untouched (`untouchedB`) and
its roots' places as they were, the condition of `SymRun.others`: the
activation's arrival there in `m` and the one in `m'`, under its witness. A
step of the only strand of both machines concerns every activation. -/
def checkUntouched {σ : StateSetting} (c : Case σ) (m m' : Machine WPt) (w : Watch) : Watch :=
  if m.strands.length ≤ 1 && m'.strands.length ≤ 1 then w
  else
    let mine := concernedActs m m'
    let who := match steppedStrand m m' with
      | some (st, _) => s!"the step of strand {st.id}"
      | none => "a step of the host"
    w.cover.acts.foldl (init := w) fun w (act, wit) =>
      if mine.contains act then w
      else
        match c.targets[SPt.of wit.last]?, List.lookup act w.entries with
        | some t, some entry =>
          let (a, v) := wit.atPoint (c.seenAt m) act wit.last m.store entry
          let (a', _) := wit.atPoint (c.seenAt m') act wit.last m'.store entry
          let joining := (m.strands.find? fun st => st.frames.any (·.act == act)).any fun st =>
            match st.mode with
            | .joining _ _ _ => true
            | _ => false
          let cv := { w.cover with untouched := w.cover.untouched + 1,
                                   untouchedJoining := w.cover.untouchedJoining + (if joining then 1 else 0) }
          let placed := t.state.roots.all fun (r, _) => a.place r == a'.place r
          if untouchedB σ t.state v a a' && placed then { w with cover := cv }
          else
            let changed := (coverPlaces σ t.state v a).find? fun q =>
              !sameHeld (a.store.get? q) (a'.store.get? q)
            let what := match changed with
              | some q => s!"changes {reprStr q}"
              | none => "changes a root's place"
            let why := s!"{who} {what}, which activation {act} reads at {wit.last.fn} at {wit.last.pos}, phase {wit.last.phase}"
            { w with cover := { cv with touched := if cv.touched.size ≥ 20 then cv.touched else cv.touched.push why } }
        | _, _ => w

/-- Observe one step from `m` to `m'` and evaluate what it owes. The fragment
runs one strand, and its rows make only transfers, calls and returns; the
first case runs several, and an arrival may follow a step that was not a
transfer, as the end of an atomic statement. A transfer, with the bindings
whose scope it leaves recorded and no release under the provisional
parameters, moves the running frame to a point, a call pushes the callee's
frame at its first point, and a return pops the running frame, or ends the
execution where it is the entry's. A return owes the returning function's
postconditions. The step's arrivals are those `stepArrivals` gives, from
which `arrivalsOf` reads the arrivals a statement of part L14 quantifies
over; each point an arrival reaches carries what the walk to it passed, owed
in the state the step leaves, a call's arrival also owes the callee's
requirements, and at each arrival the state monitor decides STATE-1
(`arriveAt`): a transfer's, over the edge from the activation's last arrived
point; a call's, at the callee's entry; and a return's, at the caller's
continuation, the call's result being the value returned. -/
def observe {σ : StateSetting} (c : Case σ) (m m' : Machine WPt) (w : Watch) : Watch :=
  let w := checkUntouched c m m' w
  let c := c.seenAt m'
  let arrivals := stepArrivals m m'
  let w := { w with seen := w.seen + arrivals.length }
  let (result, w) : Option Held × Watch :=
    match steppedStrand m m' with
    | some (st, st') =>
      match st.pending, st.mode, st.frames with
      | [], .run, f :: callers =>
        let returns := m'.ended.isSome || decide (st'.frames.length ≤ callers.length)
        let result := if returns then returnValue c st f m.store else none
        let w := if returns then
            let w := returned c st f m.store w
            { w with cover := { w.cover with acts := w.cover.acts.filter (·.1 != f.act) } }
          else w
        (result, w)
      | _, _, _ => (none, w)
    | none => (none, w)
  arrivals.foldl (init := w) fun w a =>
    let g := a.frame
    match a.how with
    | .back =>
      let w := passes c g.act g.point.1.fn g.point.2 m'.store w
      let src := (w.cover.acts.lookup g.act).map (·.last)
      w.arrive c g.act src g.point.1 result m'.store
    | .transfer =>
      let w := passes c g.act g.point.1.fn g.point.2 m'.store w
      let src := ((w.cover.acts.lookup g.act).map (·.last)).orElse fun _ => a.stepped.map (·.point.1)
      w.arrive c g.act src g.point.1 none m'.store
    | .enter => enterAt c g m'.store w

/-- The monitor's record before a run: no relation evaluated. -/
def Watch.initial {σ : StateSetting} (c : Case σ) : Watch :=
  { evaluated := Array.replicate c.count false, instances := Array.replicate c.count 0 }

/-- Run a case with the monitor: the entry's requirements and what the walk
to its first point passes are owed at the start. -/
def watchRun {σ : StateSetting} (c : Case σ) : Outcome WPt × Watch :=
  let code : Watched := ⟨c.code, preparedRows c⟩
  let rec watchFrom : Nat → Machine WPt → Watch → Outcome WPt × Watch
    | 0, m, w => (.outOfFuel m, w)
    | n + 1, m, w =>
      match m.ended with
      | some v => (.ended v m, w)
      | none =>
        match pick code {} m with
        | some m' => watchFrom n m' (observe c m m' w)
        | none => (.stopped (stopsOf code {} m) m, w)
  let m := Machine.start code c.keepsTrace
  watchFrom budget m (startWatch c m (Watch.initial c))

/-- The monitor over the machines of an execution listed from its start, each
step observed from the machine before it. -/
def watchMachines {σ : StateSetting} (c : Case σ) : List (Machine WPt) → Watch
  | [] => Watch.initial c
  | m :: rest =>
    (rest.foldl (fun (acc : Machine WPt × Watch) m' => (m', observe c acc.1 m' acc.2)) (m, startWatch c m (Watch.initial c))).2

/-- The monitor's record just after the step of an execution that first
arrives at `pt`. -/
def watchUntil {σ : StateSetting} (c : Case σ) (pt : SourcePt) : Machine WPt → List (Machine WPt) → Watch → Option Watch
  | _, [], _ => none
  | m, m' :: rest, w =>
    let w' := observe c m m' w
    if (stepArrivals m m').any (·.frame.point.1 == pt) then some w' else watchUntil c pt m' rest w'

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

/-- The monitor's own probe of the place of a root that stands for what a
reference points to. The fragment's setting has no references, so no run
reaches such a root; this builds a state with one root `x^` whose version is
a value of its own, and stores where the binding `x` holds a reference to a
place holding that value. The monitor must place `x^` where `x` pointed at the
activation's entry: it decides STATE-1 with no problem there, also after the
body binds `x` to another place; it reports a root whose reference
binding holds nothing; and where the place the reference points to holds
another value, it decides again, not taking the arrival for one decided
before. -/
def referentRootProbeProblems : List String :=
  match judgeRecord .source (entryProbe.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ =>
    let c := Case.of tree
    let ty := Whitefoot.Ty.int .u64
    let st : Fixture.SrcState :=
      ((({} : Fixture.SrcState).addNode "w" (.val .own) ty).addNode "ver" (.ver (.value "w")) ty).setRoot "x^" "ver"
    let target : StateTarget Fixture.sourceStateSetting := { index := 0, state := st, roots := ["x^"] }
    let act : ActId := ([], 0)
    let dst : SourcePt := { fn := "main", pos := [] }
    let q : Place := Place.binding act "cell"
    let five : Held := .owned (.int 64 false 5)
    let six : Held := .owned (.int 64 false 6)
    let witness : Witness := ({ last := dst } : Witness).setOwn "w" (some five)
    let storeWith (h : Held) : Store :=
      { roots := [(Root.binding act "x", Held.ref q), (q.root, h)] }
    let (cv, w) := coverAt c {} act dst (some target) witness (storeWith five) (storeWith five)
    let (cvAgain, _) := coverAt c cv act dst (some target) w (storeWith six) (storeWith five)
    let bare : Store := { roots := [(q.root, five)] }
    let (cvNone, _) := coverAt c {} act dst (some target) witness bare bare
    -- The body binds `x` to a place that holds another value.
    let other : Place := Place.binding act "other"
    let bound : Store := { roots := [(Root.binding act "x", Held.ref other), (other.root, six), (q.root, five)] }
    let (cvBound, _) := coverAt c {} act dst (some target) witness bound (storeWith five)
    (if cv.failures.isEmpty && cv.contents.length == 1 then []
      else ["the referent probe: the root x^ is not placed where x points: " ++ ", ".intercalate cv.failures.toList]) ++
    (if cvNone.failures.isEmpty then ["the referent probe: a root whose reference binding holds nothing is not reported"]
      else []) ++
    (if cvBound.failures.isEmpty then []
      else ["the referent probe: a parameter bound again moves its referent's root: " ++ ", ".intercalate cvBound.failures.toList]) ++
    (if cvAgain.failures.size > cv.failures.size && cvAgain.again == cv.again then []
      else ["the referent probe: an arrival whose referent changed is taken for one decided before"])
  | _ => ["the referent probe: part L2's syntactic stages reject its source"]

/-- The places each header of `main` lists, none of them a measure's word or
below an unknown tail, for
the loops at the positions given, in the fragment's symbolic code of the program `text`. -/
def mainHeaderWrites (text : String) (loops : List SPos) : Option (List (List (String × SPath))) :=
  match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ =>
    let src := readSource tree
    let d := Fixture.typeDeclsOf tree
    let c := Fixture.srcCode src (Fixture.fnInfos tree src d) d
    loops.mapM fun q =>
      match SymCode.into c { fn := "main", pos := q, tag := "header" } with
      | .header _ _ h => h.writes.mapM fun (r, c) => if c.word.isNone && c.above.isNone then some (r, c.path) else none
      | _ => none
  | _ => none

/-- A loop header lists a direct assignment only where a path from it
reaches a next-header input [STATE-5]. In the conformance case
`ent5-pos-break-free-inner-return-kill`, whose assignment is followed by a
`return`, neither loop's header lists `x`; where the `return` is a `break`,
the outer header lists it and the inner one still does not. -/
def headerWritesProbeProblems (text : String) : List String :=
  let x := binderName "x" [0]
  let returned := "return std::process::exit_status(code: 0_u8);"
  let broken := text.replace returned "break;"
  (if mainHeaderWrites text [[1], [1, 0, 1]] == some [[], []] then []
    else ["the header probe: a write followed by a return is listed at a loop header"]) ++
  (if broken != text && mainHeaderWrites broken [[1], [1, 0, 1]] == some [[(x, [])], []] then []
    else ["the header probe: a write followed by a break out of the inner loop is not listed at the outer header only"])

/-- The problems of one run of a program under the monitor: a condition of
`CodeFormed` that does not hold, a failure of STATE-1 at an arrival, a
relation that does not hold, or a run that does not end. -/
def monitoredRunProblems (what text : String) : List String :=
  match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ =>
    let c := Case.of tree (Fixture.typeDeclsOf tree)
    let (outcome, w) := watchRun c
    (c.premises ()).1.map (s!"the {what} probe: a premise does not hold: " ++ ·) ++
      w.cover.failures.toList.map (s!"the {what} probe: " ++ ·) ++
      w.cover.drifted.toList.map (s!"the {what} probe: a version does not follow the store: " ++ ·) ++
      w.failures.toList.map (s!"the {what} probe: " ++ ·) ++
      (match outcome with
       | .ended .. => []
       | _ => [s!"the {what} probe: the run does not end"])
  | _ => [s!"the {what} probe: part L2's syntactic stages reject its source"]

/-- A program whose `main` runs `body` and returns. -/
def matchProbeMain (body : List String) : String :=
  "fn pick(count: u64) -> r: u64 pure {\n  return count;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n" ++
    "".intercalate (body.map (· ++ "\n")) ++
    "  return std::process::exit_status(code: 0_u8);\n}\n"

/-- A loop whose body is a `match` on `m` that sets `k` in its first arm and
`m` in its second, left once `k` is set. -/
def matchLoopProbe (first : String) : String :=
  matchProbeMain [s!"  let m = {first};", "  let k = 0_u64;", "  loop {", "    match m {",
    "      0_u64 => {", "        set k = 1_u64;", "      }", "      else => {", "        set m = 0_u64;", "      }",
    "    }", "    if k == 1_u64 {", "      break;", "    }", "  }"]

/-- A `match` whose arms are empty blocks. Each arm has a point of its own
(`leavePhase`), from which the run goes on past the statement. -/
def matchEmptyProbe (first : String) : String :=
  matchProbeMain [s!"  let m = {first};", "  match m {", "    0_u64 => {", "    }", "    else => {", "    }", "  }"]

/-- A `match` on the result of a call that enters a function of the source:
its edges leave the point after the call. -/
def matchCallProbe (first : String) : String :=
  matchProbeMain [s!"  let m = pick(count: {first});", "  match pick(count: m) {", "    0_u64 => {", "      set m = 1_u64;",
    "    }", "    else => {", "      set m = 0_u64;", "    }", "  }"]

/-- The phase of the point at which the join after the `match` of a probe
program's `main`, at position [1], forks. -/
def forkPhaseAfterMatch (text : String) : Option Nat :=
  match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ =>
    let src := readSource tree
    let c := Fixture.srcCode src (Fixture.fnInfos tree src)
    match SymCode.into c { fn := "main", pos := [2] } with
    | .join _ fork _ => some fork.phase
    | _ => none
  | _ => none

/-- The monitor follows a `match` through each arm: a loop's, an empty arm's
and a call scrutinee's, each run once for each arm it has. A loop header lists
the writes of both of the arms. -/
def matchProbeProblems : List String :=
  let both (text : String) : Bool :=
    (mainHeaderWrites text [[2]]).any fun hs =>
      hs.length == 1 && hs.all fun ws =>
        ws.length == 2 && ws.contains (binderName "m" [0], []) && ws.contains (binderName "k" [1], [])
  (["0_u64", "5_u64"].flatMap fun first =>
    monitoredRunProblems s!"match in a loop from {first}" (matchLoopProbe first) ++
    monitoredRunProblems s!"match of empty arms from {first}" (matchEmptyProbe first) ++
    monitoredRunProblems s!"match of a call from {first}" (matchCallProbe first)) ++
  (if both (matchLoopProbe "5_u64") then []
    else ["the match probe: a loop header does not list the writes of both arms of its match"]) ++
  (if forkPhaseAfterMatch (matchCallProbe "5_u64") == some 1 then []
    else ["the match probe: the join after a match on a call does not fork at the point after the call"])

/-- A `match` of three empty arms, whose join has an input from the point of
each. -/
def matchThreeEmptyProbe (first : String) : String :=
  matchProbeMain [s!"  let m = {first};", "  match m {", "    0_u64 => {", "    }", "    1_u64 => {", "    }",
    "    else => {", "    }", "  }"]

/-- Matches nested in a loop: the first arm sets and continues, the second
holds a match whose last arm leaves the loop, the third returns. -/
def matchNestedLoopProbe (first : String) : String :=
  matchProbeMain [s!"  let m = {first};", "  let k = 0_u64;", "  loop {", "    match m {",
    "      0_u64 => {", "        set m = 1_u64;", "        continue;", "      }",
    "      1_u64 => {", "        match k {", "          0_u64 => {", "            set k = 1_u64;", "          }",
    "          else => {", "            break;", "          }", "        }", "      }",
    "      else => {", "        return std::process::exit_status(code: 0_u8);", "      }",
    "    }", "  }"]

/-- A counted loop whose body is a `match` of two empty arms: the points of
both go on to the loop's update. -/
def matchCountedEmptyProbe (first : String) : String :=
  matchProbeMain [s!"  let m = {first};", "  for (j in 0_u64..2_u64) {", "    match m {", "      0_u64 => {", "      }",
    "      else => {", "      }", "    }", "  }"]

/-- A loop that ends in a `match` of empty arms, the point of each of which
gives the header a next-header input. -/
def matchLastInLoopProbe (first : String) : String :=
  matchProbeMain [s!"  let m = {first};", "  let k = 0_u64;", "  loop {", "    if k == 1_u64 {", "      break;", "    }",
    "    set k = 1_u64;", "    match m {", "      0_u64 => {", "      }", "      else => {", "      }", "    }", "  }"]

/-- A counted loop with a `match` whose arm sets from a call that enters a
function of the source. -/
def matchCallInArmProbe (first : String) : String :=
  matchProbeMain [s!"  let m = {first};", "  let k = 0_u64;", "  for (j in 0_u64..3_u64) {", "    match m {",
    "      0_u64 => {", "        set k = pick(count: k);", "      }", "      else => {", "        set m = 0_u64;", "      }",
    "    }", "  }"]

/-- The matches the first probes leave out, each run once for each arm: three
empty arms, matches in matches under `break`, `continue` and `return`, empty
arms at a counted loop's update and at a loop's end, and a call in an arm; the
headers of the nested loop and the last-in-loop loop list the writes of every
arm that reaches them. -/
def matchCornerProbeProblems : List String :=
  let writes (text : String) (n : Nat) (roots : List String) : Bool :=
    (mainHeaderWrites text [[2]]).any fun hs =>
      hs.length == 1 && hs.all fun ws => ws.length == n && roots.all fun r => ws.any (·.1 == r)
  (["0_u64", "1_u64", "7_u64"].flatMap fun first =>
    monitoredRunProblems s!"match of three empty arms from {first}" (matchThreeEmptyProbe first) ++
    monitoredRunProblems s!"nested matches in a loop from {first}" (matchNestedLoopProbe first) ++
    monitoredRunProblems s!"match of empty arms in a counted loop from {first}" (matchCountedEmptyProbe first) ++
    monitoredRunProblems s!"match last in a loop from {first}" (matchLastInLoopProbe first) ++
    monitoredRunProblems s!"match with a call in an arm from {first}" (matchCallInArmProbe first)) ++
  (if writes (matchNestedLoopProbe "0_u64") 2 [binderName "m" [0], binderName "k" [1]] then []
    else ["the match corner probe: the header of nested matches does not list exactly the writes of m and k"]) ++
  (if writes (matchLastInLoopProbe "0_u64") 1 [binderName "k" [1]] then []
    else ["the match corner probe: the header of a loop ending in a match of empty arms does not list exactly the write of k"])


/-- What the monitor reports of the `match` of two empty arms where its code
has the first arm's edge a second time under another number: the pair of
points, whether a run takes the edge or not, and the arrival over it. Of the
code as it is it reports nothing. -/
def repeatedEdgeProblems : List String :=
  let text := matchEmptyProbe "0_u64"
  match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ =>
    let src := readSource tree
    let sym := Fixture.srcCode src (Fixture.fnInfos tree src)
    let arm : SourcePt × SourcePt :=
      ({ fn := "main", pos := [1] }, { fn := "main", pos := [1], phase := leavePhase 0 })
    let twice := { sym with arrivals := sym.arrivals.map fun (key, xs) =>
      (key, if key == arm then xs ++ xs.map ({ · with choice := some 2 }) else xs) }
    let judge := fun (s : SrcCode _) =>
      let c := Case.ofSym (Fixture.codeOf src) s Fixture.srcDerives referentBinding (fun _ => ()) false [] [] 0
      ((c.premises ()).1.length, (watchRun c).2.cover.failures.size)
    let (clean, repeated) := (judge sym, judge twice)
    (if clean == (0, 0) then [] else [s!"the repeated edge probe: the code as it is has the problems {clean}"]) ++
      (if repeated.1 == 1 && repeated.2 > 0 then []
        else [s!"the repeated edge probe: a repeated edge gives the problems {repeated}"])
  | _ => ["the repeated edge probe: part L2's syntactic stages reject its source"]

/-- A program over a struct, a struct that holds it and an enum, two of them
values of functions, whose `main` runs `body` and returns. -/
def declaredProbeMain (body : List String) : String :=
  "struct Pair {\n  left: u64;\n  right: u64;\n}\n\n" ++
  "enum Choice {\n  Missing();\n  Taken(amount: u64, spare: u64);\n}\n\n" ++
  "struct Outer {\n  mark: u64;\n  pair: Pair;\n  choice: Choice;\n}\n\n" ++
  "nocopy enum Ticket {\n  Blank();\n  Issued(number: u64);\n}\n\n" ++
  "fn make_pair(first: u64) -> made: Pair pure {\n  return Pair(left: first, right: 3_u64);\n}\n\n" ++
  "fn choose(count: u64) -> made: Choice pure {\n  if count == 0_u64 {\n    return Missing();\n  }\n" ++
    "  return Taken(amount: count, spare: 2_u64);\n}\n\n" ++
  "fn wrap(count: u64) -> made: Outer pure {\n  let inner = make_pair(first: count);\n" ++
    "  let held = choose(count: count);\n  return Outer(mark: 9_u64, pair: inner, choice: held);\n}\n\n" ++
  "fn issue(count: u64) -> made: Ticket pure {\n  if count == 0_u64 {\n    return Blank();\n  }\n" ++
    "  return Issued(number: count);\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n" ++
    "".intercalate (body.map (· ++ "\n")) ++
    "  return std::process::exit_status(code: 0_u8);\n}\n"

/-- Fields read and set, also below another field, a struct field set whole,
and a branch on a field. -/
def fieldProbe : String :=
  declaredProbeMain ["  let p = make_pair(first: 1_u64);", "  let o = wrap(count: 1_u64);", "  set p.left = 5_u64;",
    "  let x = p.left;", "  set o.pair.right = x;", "  let y = o.pair.right;", "  set p.right = y;",
    "  set o.pair = p;", "  let z = o.pair.left;", "  if z == 5_u64 {", "    set p.left = 6_u64;", "  }"]

/-- A loop that sets a field and is left once the field is set. -/
def fieldLoopProbe : String :=
  declaredProbeMain ["  let p = make_pair(first: 1_u64);", "  loop {", "    if p.left == 4_u64 {", "      break;",
    "    }", "    set p.left = 4_u64;", "  }"]

/-- A loop whose field assignment is followed by a `return`. -/
def fieldReturnProbe : String :=
  declaredProbeMain ["  let p = make_pair(first: 1_u64);", "  loop {", "    set p.left = 4_u64;",
    "    return std::process::exit_status(code: 0_u8);", "  }"]

/-- A loop over reference parameters whose body sets one field of a pair,
runs `extra` and ends in two calls that each write through another parameter:
the back edge follows the second call's return, and the field the loop leaves
alone holds what it held on entering. -/
def partLoopProbe (extra : List String) : String :=
  "struct Pair {\n  left: u64;\n  right: u64;\n}\n\n" ++
  "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {\n  set slot^ = value;\n  return unit;\n}\n\n" ++
  "fn turn(p: &Pair, a: &u64, b: &u64) -> result: unit writes(p), writes(a), writes(b) {\n" ++
    "  for (i in 0_u64..3_u64) {\n" ++ "".intercalate (extra.map (· ++ "\n")) ++
    "    store(slot: a, value: i);\n    store(slot: b, value: 5_u64);\n  }\n  return unit;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n  let p = Pair(left: 1_u64, right: 7_u64);\n" ++
    "  let a = 0_u64;\n  let b = 0_u64;\n  turn(p: &p, a: &a, b: &b);\n  let kept = p.right;\n" ++
    "  return std::process::exit_status(code: 0_u8);\n}\n"

/-- The versions the monitor reports not to follow the store in the loop over
one field of a parameter where the loop's header lists the other field: the
header's version then takes the field the loop leaves alone from the store and
keeps the written one as it was on entering. Of the code as it is it reports
none. -/
def partHeaderProblems : List String :=
  let text := partLoopProbe ["    set p^.left = i;"]
  match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ =>
    let src := readSource tree
    let d := Fixture.typeDeclsOf tree
    let sym := Fixture.srcCode src (Fixture.fnInfos tree src d) d
    let other := fun (h : HeaderInfo) =>
      { h with writes := h.writes.map fun (r, c) =>
          (r, if c.path == [.field "left"] then { c with path := [.field "right"] } else c) }
    let changed := { sym with table := sym.table.map fun (q, i) =>
      (q, match i with | .header e acts h => .header e acts (other h) | i => i) }
    let judge := fun (s : SrcCode _) =>
      let case_ := Case.ofSym (Fixture.codeOf src) s Fixture.srcDerives referentBinding (fun _ => ()) false [] [] 0
      (watchRun case_).2.cover.drifted.size
    let (clean, wrong) := (judge sym, judge changed)
    (if clean == 0 then [] else [s!"the part header probe: {clean} versions of the code as it is do not follow the store"]) ++
      (if wrong > 0 then []
        else ["the part header probe: a header that lists the other field has every version follow the store"])
  | _ => ["the part header probe: part L2's syntactic stages reject its source"]

/-- A program whose `turn` runs `body` over two reference parameters, a grid
of a pair, three cells and a choice, and another pair. -/
def headerPartProgram (body : List String) : String :=
  "struct Pair {\n  left: u64;\n  right: u64;\n}\n\n" ++
  "enum Choice {\n  Missing();\n  Taken(amount: u64, spare: u64);\n}\n\n" ++
  "struct Grid {\n  pair: Pair;\n  cells: Array<u64, 3>;\n  choice: Choice;\n}\n\n" ++
  "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {\n  set slot^ = value;\n  return unit;\n}\n\n" ++
  "fn mark(pair: &Pair, value: u64) -> result: unit writes(pair.left) {\n  set pair^.left = value;\n  return unit;\n}\n\n" ++
  "fn turn(g: &Grid, q: &Pair) -> result: unit writes(g), writes(q) {\n" ++
    "".intercalate (body.map (· ++ "\n")) ++ "  return unit;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n  let zeros = array_filled::<u64, 3>(value: 0_u64);\n" ++
    "  let first = Pair(left: 11_u64, right: 17_u64);\n  let choice = Taken(amount: 13_u64, spare: 19_u64);\n" ++
    "  let g = Grid(pair: first, cells: zeros, choice: choice);\n  let q = Pair(left: 21_u64, right: 27_u64);\n" ++
    "  turn(g: &g, q: &q);\n  return std::process::exit_status(code: 0_u8);\n}\n"

/-- Loops that write part of a parameter's referent by each way a body can:
through another reference, one bound again in the loop, one of either
parameter, calls that write through a parameter and through a reference, an
inner loop, a subscript that changes in the loop, a variant and its payload. -/
def headerPartPrograms : List (String × List String) :=
  [("a write through a reference", ["  let r = &g^.pair.left;", "  for (i in 0_u64..3_u64) {", "    set r^ = i;", "  }"]),
   ("a reference bound in the loop", ["  for (i in 0_u64..3_u64) {", "    let r = &g^.pair;", "    set r^.left = i;", "  }"]),
   ("a reference bound again", ["  let r = &g^.pair.left;", "  for (i in 0_u64..3_u64) {", "    set r^ = i;",
      "    set r = &q^.left;", "  }"]),
   ("a reference to either parameter", ["  for (i in 0_u64..3_u64) {", "    let r = &q^.left;", "    if i == 1_u64 {",
      "      set r = &g^.pair.left;", "    }", "    set r^ = i;", "  }"]),
   ("a call on a part", ["  for (i in 0_u64..3_u64) {", "    mark(pair: &g^.pair, value: i);", "  }"]),
   ("a call through a reference", ["  let r = &g^.pair;", "  for (i in 0_u64..3_u64) {", "    mark(pair: r, value: i);",
      "    store(slot: &r^.left, value: 5_u64);", "  }"]),
   ("an inner loop", ["  for (i in 0_u64..2_u64) {", "    for (j in 0_u64..2_u64) {", "      set g^.pair.left = j;", "    }",
      "    set q^.left = i;", "  }"]),
   ("an inner loop through a reference", ["  let r = &g^.pair;", "  for (i in 0_u64..2_u64) {", "    for (j in 0_u64..2_u64) {",
      "      set r^.left = j;", "      if j == i {", "        break;", "      }", "    }", "    set r = q;", "  }"]),
   ("a changing subscript", ["  for (i in 0_u64..3_u64) {", "    set g^.cells[i] = 5_u64;", "  }"]),
   ("a subscript the body sets", ["  let k = 0_u64;", "  loop {", "    if k == 3_u64 {", "      break;", "    }",
      "    store(slot: &g^.cells[k], value: 5_u64);", "    set k = k + 1_u64;", "  }"]),
   ("a variant", ["  for (i in 0_u64..3_u64) {", "    if i == 1_u64 {", "      set g^.choice = Missing();", "    } else {",
      "      set g^.choice = Taken(amount: i, spare: i);", "    }", "  }"]),
   ("a payload", ["  for (i in 0_u64..3_u64) {", "    match g^.choice {", "      Missing() => {", "      }",
      "      Taken(amount: a, ..) => {", "        set g^.choice.Taken.amount = i;", "      }", "    }", "  }"]),
   ("a part and then the whole", ["  let other = q^;", "  for (i in 0_u64..3_u64) {", "    set g^.pair.left = i;",
      "    set g^.pair = other;", "  }"])]

/-- Change only the list at `q`, keeping the other headers and the original
edges. Recompute every input before looking for a witness, so a missing
predecessor cannot silently remove a back edge from the test. -/
def omissionProblems {σ : StateSetting} (sym : SrcCode σ) (derives : State σ → Obligation → Bool)
    (q e : SPt) (acts : List (Act σ)) (less : HeaderInfo) (root : String) : List String :=
  let changed := { sym with table := sym.table.map fun (p, i) =>
    (p, if p == q then .header e acts less else i) }
  let states := statesOf changed derives
  let inputs := (sym.nexts.lookup q).bind fun edges => edges.mapM fun (p, back) =>
    (states.lookup p).map (·.applyAll back)
  match states.lookup e, states.lookup q, inputs with
  | some st, some head, some nexts =>
    let entering := st.applyAll acts
    let before := less.unlisted entering head
    let after := nexts.map (less.unlisted entering)
    if nexts.isEmpty then ["no back edge"]
    else if !before.isEmpty then [s!"already missing at the header: {before}"]
    else if after.any (·.contains root) then []
    else [s!"no back edge reports {root}, got {after}"]
  | _, _, _ => ["missing entry, header or back-edge input"]

/-- Every original program passes. Removing all writes makes a version
disagree with the store and fails formation. For each single omission, a
rebuilt input must expose a write the rebuilt header alone does not. -/
def headerPartChecks : List (List String × Nat × Nat × Nat) :=
  headerPartPrograms.map fun (what, body) =>
    let text := headerPartProgram body
    let problems := monitoredRunProblems s!"header parts, {what}" text
    match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
    | .derived tree _ =>
      let src := readSource tree
      let d := Fixture.typeDeclsOf tree
      let sym := Fixture.srcCode src (Fixture.fnInfos tree src d) d
      let silent := { sym with table := sym.table.map fun (q, i) =>
        (q, match i with | .header e acts h => .header e acts { h with writes := [] } | i => i) }
      let omissions := sym.table.flatMap fun (q, i) => match i with
        | .header e acts h => (Fixture.withoutPlace h).map fun (r, place, less) =>
          (omissionProblems sym Fixture.srcDerives q e acts less r).map fun problem =>
            s!"the header parts, {what} probe at {q.pos} without {r} {repr place}: {problem}"
        | _ => []
      let case_ := Case.ofSym (Fixture.codeOf src) silent Fixture.srcDerives referentBinding (fun _ => ()) false [] [] 0
      let drift := if (watchRun case_).2.cover.drifted.isEmpty then
        [s!"the header parts, {what} probe: headers that list no write have every version follow the store"]
        else []
      let gaps := if (case_.premises ()).1.any fun p => (p.splitOn "the header does not list").length > 1 then []
        else [s!"the header parts, {what} probe: headers that list no write are taken to list what the inputs write"]
      let missing := if omissions.isEmpty then
        [s!"the header parts, {what} probe: no place to remove"]
        else omissions.flatten
      (problems ++ drift ++ gaps ++ missing, case_.headers, case_.listings, omissions.length)
    | _ => (problems, 0, 0, 0)

/-- A `match` on the scrutinee `scrutinee` over the binding `m`, an own
value, whose arm binds both payload fields, then one that binds one of them in
an arm that holds only an invariant on it, which reads the binder before it
leaves scope [REL-3]. -/
def payloadProbe (scrutinee first : String) : String :=
  declaredProbeMain [s!"  let m = choose(count: {first});", s!"  let o = wrap(count: {first});", "  let k = 0_u64;",
    s!"  match {scrutinee} \{", "    Missing() => {", "      set k = 1_u64;", "    }",
    "    Taken(amount: a, spare: b) => {", "      set k = a;", "      set k = b;", "    }", "  }",
    s!"  match {scrutinee} \{", "    Missing() => {", "    }", "    Taken(amount: a, ..) => {",
    "      invariant bounded: a <= 18446744073709551615_u64;", "    }", "  }"]

/-- A `match` in a loop: its arm reads and sets the payload of the enum it
matches, by its place, and an empty arm binds a payload each iteration. -/
def payloadLoopProbe (first : String) : String :=
  declaredProbeMain [s!"  let m = choose(count: {first});", "  for (j in 0_u64..3_u64) {", "    match m {",
    "      Missing() => {", "      }", "      Taken(amount: a, spare: b) => {", "        set m.Taken.amount = b;",
    "        let c = m.Taken.amount;", "        set m.Taken.spare = a;", "      }", "    }", "    match m {",
    "      Missing() => {", "      }", "      Taken(amount: a, ..) => {", "      }", "    }", "  }"]

/-- A `match` that consumes its scrutinee and binds its payload. -/
def payloadMoveProbe (first : String) : String :=
  declaredProbeMain [s!"  let t = issue(count: {first});", "  let k = 0_u64;", "  match move t {", "    Blank() => {",
    "    }", "    Issued(number: n) => {", "      set k = n;", "    }", "  }"]

/-- The monitor follows field and payload steps and the payloads an arm
binds: each program is run once for each arm it has, and a loop's header lists
a field assignment with its path only where the header is reached after it. -/
def declaredTypeProbeProblems : List String :=
  let p := binderName "p" [0]
  monitoredRunProblems "field" fieldProbe ++
  monitoredRunProblems "field in a loop" fieldLoopProbe ++
  monitoredRunProblems "field before a return" fieldReturnProbe ++
  monitoredRunProblems "one field of a parameter in a loop" (partLoopProbe ["    set p^.left = i;"]) ++
  monitoredRunProblems "one field of a parameter by a call in a loop" (partLoopProbe ["    store(slot: &p^.left, value: i);"]) ++
  partHeaderProblems ++
  (["0_u64", "6_u64"].flatMap fun first =>
    (["m", "o.choice", s!"choose(count: {first})"].flatMap fun scrutinee =>
      monitoredRunProblems s!"payload of {scrutinee} from {first}" (payloadProbe scrutinee first)) ++
    monitoredRunProblems s!"payload in a loop from {first}" (payloadLoopProbe first) ++
    monitoredRunProblems s!"moved payload from {first}" (payloadMoveProbe first)) ++
  (if mainHeaderWrites fieldLoopProbe [[1]] == some [[(p, [.field "left"])]] then []
    else ["the field probe: a loop header does not list exactly the field its body sets"]) ++
  (if mainHeaderWrites fieldReturnProbe [[1]] == some [[]] then []
    else ["the field probe: a loop header lists a field set only before a return"])

/-- A binder is the same value as a later read of its payload by its place
[STATE-3]: in the state after `let c = m.Taken.amount`, the versions of `a`
and `c` hold one value, and that of `b` another. -/
def payloadValueProblems : List String :=
  let text := declaredProbeMain ["  let m = choose(count: 6_u64);", "  let k = 0_u64;", "  match m {",
    "    Missing() => {", "    }", "    Taken(amount: a, spare: b) => {", "      let c = m.Taken.amount;",
    "      set k = c;", "    }", "  }"]
  match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ =>
    let src := readSource tree
    let d := Fixture.typeDeclsOf tree
    let code := Fixture.srcCode src (Fixture.fnInfos tree src d) d
    let after : SPt := { fn := "main", pos := [2, 1, 1] }
    let held := fun (root : String) => do
      let st ← stateAt code Fixture.srcDerives after
      let node ← (st.rootVer root).bind st.node?
      match node.kind with
      | .ver (.value v) => some v
      | _ => none
    let a := held (binderName "a" [2, 1])
    if a.isSome && a == held (binderName "c" [2, 1, 0]) && a != held (binderName "b" [2, 1]) then []
    else ["the payload value probe: a binder and the read of its payload by its place are not one value"]
  | _ => ["the payload value probe: part L2's syntactic stages reject its source"]

/-- A `match` on `scrutinee`, over a reference `r`, gives its point these
many edges, its second arm written `arm`. -/
def referenceMatchEdges (scrutinee arm : String) : Option Nat :=
  let text := declaredProbeMain ["  let m = choose(count: 6_u64);", "  let r = &m;", s!"  match {scrutinee} \{",
    "    Missing() => {", "    }", s!"    {arm} => \{", "    }", "  }"]
  match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ =>
    let src := readSource tree
    let d := Fixture.typeDeclsOf tree
    (src.fn? "main").map fun f =>
      (symEdgesOf Fixture.params (Fixture.sourceParams src (Fixture.fnInfos tree src d) d) src f
        { fn := "main", pos := [2] }).length
  | _ => none

/-- A `match` of two empty arms on `scrutinee`, over a reference `r` to
`m`. -/
def referenceMatchEmptyProbe (scrutinee first : String) : String :=
  declaredProbeMain [s!"  let m = choose(count: {first});", "  let r = &m;", s!"  match {scrutinee} \{",
    "    Missing() => {", "    }", "    Taken(..) => {", "    }", "  }"]

/-- A `match` gives an edge for each arm, through a reference as by the own
place, whether or not an arm binds a payload [OWN-13], and a run takes the
edge of the arm its scrutinee's value selects. -/
def referenceMatchProblems : List String :=
  let got := [referenceMatchEdges "r^" "Taken(..)", referenceMatchEdges "r^" "Taken(amount: a, ..)",
    referenceMatchEdges "m" "Taken(amount: a, ..)"]
  (["0_u64", "6_u64"].flatMap fun first => ["r^", "&m", "&r^"].flatMap fun scrutinee =>
    monitoredRunProblems s!"match of empty arms on {scrutinee} from {first}"
      (referenceMatchEmptyProbe scrutinee first)) ++
  (if got == [some 2, some 2, some 2] then []
    else [s!"the reference match probe: the matches give {got} edges, expected 2 each"])

/-- What the machine does with the payload binders `a` and `b`, written in
that order, where the arm that binds them ends, `body` its statements: they
leave scope together, and the release parameter is given them, the last
declared first [REF-2, STOR-3]. The parameter here releases those two alone,
so that the releases a strand owes show the order it was given. -/
def armScopeEndProblems (what : String) (body : List String) : List String :=
  let text := declaredProbeMain (["  let m = choose(count: 6_u64);", "  let k = 0_u64;", "  match m {",
    "    Missing() => {", "    }", "    Taken(amount: a, spare: b) => {"] ++ body ++ ["    }", "  }"])
  match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
  | .derived tree _ =>
    let act : ActId := ([], 0)
    let binders := ["b", "a"].map (binderName · [2, 1])
    let code : SourceCode := { Fixture.codeOf (readSource tree) with
      params := { Fixture.params with
        release := fun _ act gone => (gone.filter binders.contains).map fun b => (Place.binding act b, fun _ => []) } }
    let run : List (Machine SourcePt) := FirstCaseProbe.picked code {} 600 (Machine.start code)
    let ends : List (List Root) := match run.getLast? with
      | some m => m.trace.toList.filterMap fun e =>
          match e.kind with
          | .scopeEnd roots => some roots
          | _ => none
      | none => []
    let owed : List (List Place) := run.flatMap fun m => m.strands.map fun st =>
      st.pending.filterMap fun
        | .release p _ => some p
        | _ => none
    (if (run.getLast?.bind (·.ended)).isSome then [] else [s!"the scope end of {what}: the run does not end"]) ++
    (if ends.contains (binders.map (Root.binding act)) then []
      else [s!"the scope end of {what}: its two binders do not leave scope together, the last declared first"]) ++
    (if owed.contains (binders.map (Place.binding act)) then []
      else [s!"the scope end of {what}: its two binders are not released, the last declared first"])
  | _ => [s!"the scope end of {what}: part L2's syntactic stages reject its source"]

/-- The arm's end alike where it holds a statement and where it is empty. -/
def armScopeEndProbeProblems : List String :=
  armScopeEndProblems "an empty arm" [] ++
  armScopeEndProblems "an arm with a statement" ["      set k = a;"]

/-- A loop that reaches three joins in each iteration. The first keeps
`x < y` under a condition. The second lowers `x` and raises `y` on one input,
so the difference of a state form does not rise there. The third does so
again, and reads what the second carried. `further` is a requirement the
function has beside its two, and `calls` gives `main` the values to run it with. -/
def joinProbe (further : String) (calls : List (Nat × Nat)) : String :=
  "fn settle(first: u8, second: u8) -> flag: u8 pure contract {\n" ++
  "  requires first >= 2_u8;\n  requires second <= 9_u8;\n" ++ further ++ "} {\n" ++
  "  let pick = 0_u8;\n  let flag = 0_u8;\n  loop {\n" ++
  "    let x = first;\n    let y = second;\n" ++
  "    if x < y {\n      set flag = 1_u8;\n    }\n" ++
  "    if pick == 1_u8 {\n      set x = 1_u8;\n      set y = 9_u8;\n    }\n" ++
  "    if pick == 2_u8 {\n      set x = 0_u8;\n      set y = 10_u8;\n    }\n" ++
  "    if pick == 2_u8 {\n      break;\n    }\n" ++
  "    set pick = pick + 1_u8;\n  }\n  return flag;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure {\n" ++
  String.join (calls.zipIdx.map fun ((x, y), i) =>
    s!"  let r{i} = settle(first: {x}_u8, second: {y}_u8);\n") ++
  "  return std::process::exit_status(code: 0_u8);\n}\n"

/-- The monitor decides STATE-1 at every arrival of the joins of
`joinProbe`, in every iteration, for values on both sides of the comparison,
and evaluates bounds that the joins record and forms that they carry. -/
def joinProbeProblems : List String :=
  [("a condition", joinProbe "" [(4, 5), (5, 5), (8, 5)]),
   ("a requirement", joinProbe "  requires first <= second;\n" [(4, 5), (5, 5)])].flatMap fun (what, text) =>
    monitoredRunProblems s!"join under {what}" text ++
    match judgeRecord .source (text.toUTF8.toList.map (·.toNat)) with
    | .derived tree _ =>
      let (_, w) := watchRun (Case.of tree)
      (if (w.cover.facts.lookup FactSource.join).getD 0 > 0 && (w.cover.contents.lookup "join").getD 0 > 0 then []
        else [s!"the join under {what} probe: no bound or joined version was compared"]) ++
      (if w.cover.carried > 0 then []
        else [s!"the join under {what} probe: no form a join carries was decided"]) ++
      (if w.cover.arrivals == w.seen then []
        else [s!"the join under {what} probe: {w.cover.arrivals} arrivals decided, the machine reports {w.seen}"])
    | _ => []

/-- A loop whose last statement calls a function that writes `c`, which the
loop's invariant reads: the call's arrival passes the header to the body's
first point, whose state comes from the one that entered the loop and has
nothing of the call [STATE-5]. The reference is formed in the call, bound in
the body, or bound before the loop. -/
def callAtLoopEndProblems : List String :=
  [("formed in the call", "", ["    bump(slot: &c);"]),
   ("bound in the body", "", ["    let h = &c;", "    bump(slot: h);"]),
   ("bound before the loop", "  let h = &c;\n", ["    bump(slot: h);"])].flatMap fun (what, before, last) =>
    monitoredRunProblems s!"call at a loop's end, its reference {what}," <|
      "fn bump(slot: &u64) -> made: u64 writes(slot) {\n  set slot^ = 9_u64;\n  return 3_u64;\n}\n\n" ++
      matchProbeMain (["  let c = 1_u64;\n" ++ before ++ "  loop (", "    invariant small: c <= 9_u64", "  ) {",
        "    if c == 9_u64 {", "      break;", "    }"] ++ last ++ ["  }"])

/-- A loop whose body binds the reference `r` again, to `to`. Its invariant
reads what `r` refers to, which is 7 where that is `t`. -/
def rebindingProbe (to : String) : String :=
  matchProbeMain ["  let t = 7_u64;", "  let z = 3_u64;", "  let r = &t;", "  let k = 0_u64;", "  loop {",
    "    invariant low: r^ >= 5_u64;", "    if k == 1_u64 {", "      break;", "    }", s!"    set r = &{to};",
    "    set k = 1_u64;", "  }"]

/-- The case of `rebindingProbe`, in the first case's setting under the one
derivation. The loop's header is made to record that `r` refers to `t` alone,
whatever the body binds it to, and both the header and the invariant statement
after it state that what `r` refers to is at least 5. -/
def rebindingCase (to : String) : Except String (Case firstCaseStateSetting) := do
  let .derived tree _ := judgeRecord .source ((rebindingProbe to).toUTF8.toList.map (·.toNat))
    | throw "part L2's syntactic stages reject its source"
  let src := readSource tree
  let low : Rel := .cmp .ge (.deref (.name "r")) (.lit 64 false 5)
  let sp := { stateParamsOf firstCaseParams src with
    headerInvariants := fun f _ => if f.name == "main" then [.rel "low" low] else []
    localInvariant := fun f _ =>
      if f.name == "main" then some { name := "low", rel := low, certificate := none } else none }
  let sym := srcCode firstCaseParams sp src
  let derives := ObligationProblem.derives (σ := firstCaseStateSetting)
  let t := binderName "t" [0]
  let r := binderName "r" [2]
  let some (H, p, acts, h) := sym.table.findSome? fun (q, i) =>
      match i with
      | .header p acts h => some (q, p, acts, h)
      | _ => none
    | throw "its code has no loop header"
  if !h.summaries.any (·.1 == r) then throw "its loop header has no summary of r"
  let h := { h with summaries := h.summaries.map fun (x, ls) => (x, ls.filter (·.root == t)) }
  let sym := { sym with table := sym.table.map fun (q, i) => if q == H then (q, .header p acts h) else (q, i) }
  return Case.ofSym { source := src, params := firstCaseParams } sym derives referentBinding ValidityDigest.ofTrace true
    [] [] 0

/-- A read through a reference a loop binds again has the source its header
records [STATE-5]: with the body binding `r` to `t` every premise and arrival
holds, reads were compared with that record, and the run ends. With the body
binding it to `z`, the valuation gives the header's version of `r` a reference
to `z`, and the invariant's read after the header has no source. -/
def rebindingProblems : List String :=
  let run := fun (to : String) => (rebindingCase to).map fun c => (c.premises (), watchRun c)
  (match run "t" with
   | .error e => [s!"the rebinding probe: {e}"]
   | .ok ((premises, _), outcome, w) =>
     premises.map (s!"the rebinding probe: a premise does not hold: " ++ ·) ++
       w.cover.failures.toList.map ("the rebinding probe: " ++ ·) ++
       (if w.cover.sources ≥ 2 then [] else [s!"the rebinding probe: {w.cover.sources} reads were compared with their record"]) ++
       (match outcome with
        | .ended .. => []
        | _ => ["the rebinding probe: the run does not end"])) ++
  (match run "z" with
   | .error e => [s!"the rebinding probe to another place: {e}"]
   | .ok (_, _, w) =>
     if w.cover.failures.toList.any fun f => (f.splitOn "a read has no source").length > 1 then []
     else [s!"the rebinding probe to another place: no read without a source is reported: {w.cover.failures}"])

/-- The places a run evaluates, as a report names them. -/
def places : List (PlaceKind × String) :=
  [(.requirement, "requires"), (.postcondition, "ensures"),
   (.headerInvariant, "loop header invariants"), (.localInvariant, "invariant statements")]

/-! ## The first concurrent case under the state monitor -/

/-- The first case's code as the monitor runs it: the construct table's rows,
each point carrying what the walk to it passed. -/
def firstWatched : Watched := ⟨{ source := firstCaseSource, params := firstCaseParams }, {}⟩

/-- The monitor's case over a symbolic code of the first case, its roots that
stand for what a reference refers to placed by `referent`. The first case
writes no relation. -/
def firstCaseOf (sym : SrcCode firstCaseStateSetting) (referent : String → Option String) :
    Case firstCaseStateSetting :=
  Case.ofSym firstWatched.code sym firstCaseDerives referent ValidityDigest.ofTrace true [] [] 0

/-- The machines of the first case's execution as `run` picks its steps, on the
code the monitor runs. -/
def firstWatchedMachines : List (Machine WPt) :=
  FirstCaseProbe.picked firstWatched firstCaseEnv 2000 (Machine.start firstWatched : Machine WPt)

/-- The machines of an execution that passes the second schedule, on the code
the monitor runs (`FirstCaseStates.secondMachines` on the code of the
statements). -/
def secondWatchedMachines : List (Machine WPt) :=
  let pre : List (Machine WPt) :=
    FirstCaseStates.stepsThrough firstWatched firstCaseEnv (beginsAtOneSchedule ++ [[0]])
      (Machine.start firstWatched : Machine WPt)
  match pre.getLast? with
  | some m => pre.dropLast ++ FirstCaseProbe.picked firstWatched firstCaseEnv 2000 m
  | none => []

/-- The point a problem is reported at: the text before its first `: `. -/
def positionsOf (ps : List String) : List String :=
  (ps.map fun p => (p.splitOn ": ").headD p).eraseDups

/-- Why the state monitor's failures do not agree with the problems of the
independent walk of `Fixtures/FirstCaseStates.lean`, if they do not. The walk
reports every arrival's problems; the monitor keeps at most 20 failures and
decides an arrival whose roots and witness are those of the last arrival
decided at its point only once. Where the monitor kept fewer than 20, the
points of its failures are exactly the walk's; where it was cut at 20, they are
among the walk's and its first is the walk's first. -/
def disagreement (monitor walk : List String) : Option String :=
  let m := positionsOf monitor
  let p := positionsOf walk
  let ok :=
    if monitor.length < 20 then m.all (p.contains ·) && p.all (m.contains ·)
    else m.all (p.contains ·) && m.head? == p.head?
  if ok then none else some s!"the monitor fails at {m}, the independent walk at {p}"

/-- Each wrong code of the first case's states, which schedule it runs, and
each failure the monitor must report: the point's start and a text in it. -/
def firstCaseControls : List (String × SrcCode firstCaseStateSetting × Bool × List (String × String)) :=
  [("no scope end, first schedule", FirstCaseStates.noLeave, false,
      [("main at", "the root value@[1, 0, 2, 0]^ does not hold")]),
   ("no scope end, second schedule", FirstCaseStates.noLeave, true,
      [("main at", "the root value@[1, 0, 2, 0]^ does not hold")]),
   ("guard on the wrong edge", FirstCaseStates.guardInverted, false,
      [("wait_until_set at [0, 0, 0], phase 0", "the fact [0].0 guard holds")]),
   ("binder facts swapped", FirstCaseStates.binderSwapped, false,
      [("main at [1, 0, 0], phase 0", "the fact [1].2 inside")]),
   ("missing counted binder on entry", FirstCaseStates.missingBinder, false,
      [("main at [1], phase 2", "the root index@[1, 0] does not hold the content of its version")]),
   ("no atomic statement's edge", FirstCaseStates.noAtomic, false,
      [("main at [1, 0, 2, 0, 0], phase 0", "no state"), ("wait_until_set at [0, 0, 0], phase 0", "no state")]),
   ("moved handle not consumed", FirstCaseStates.notConsumed, false,
      [("main at [1, 0, 2], phase 0", "the root handle@[1, 0, 0] does not hold")]),
   ("starting call's result bound at its start", FirstCaseStates.boundAtStart, false,
      [("main at [1, 0, 1], phase 6", "the root pending@[1, 0, 1] does not hold")])]

/-- The problems of the state monitor's run of the first case and the
number of points checked. Both schedules use the same symbolic code.
The premises on its order, transfers and states hold, both schedules meet their
states, the arrivals the monitor decides are those the machines report, the
monitor and the independent walk of the fixtures agree on every wrong code
of the states, a root that stands for what a reference refers to must be
placed there, and the witness and the relations' roots read what they
should. -/
def firstCaseProblems : List String × Nat × List String := Id.run do
  let clean := firstCaseOf firstCaseSym referentBinding
  let (premises, points) := clean.premises ()
  let mut ps := premises.map fun f => s!"the first case: a condition of CodeFormed does not hold: {f}"
  let schedules : List (String × List (Machine WPt) × List (Machine SourcePt)) :=
    [("the first schedule", firstWatchedMachines, FirstCaseProbe.firstMachines),
     ("the second schedule", secondWatchedMachines, FirstCaseStates.secondMachines)]
  let mut notes : List String := []
  for (name, ms, sms) in schedules do
    let w := watchMachines clean ms
    let failures := w.cover.failures.toList
    unless failures.isEmpty do
      ps := ps ++ [s!"the first case, {name}: STATE-1 does not hold at an arrival: {failures}"]
    unless w.cover.touched.isEmpty do
      ps := ps ++ [s!"the first case, {name}: another source's step touches what a state reads: {w.cover.touched.toList}"]
    unless w.cover.untouched > 0 && w.cover.untouchedJoining > 0 do
      ps := ps ++ [s!"the first case, {name}: the untouched check was decided {w.cover.untouched} times, " ++
        s!"{w.cover.untouchedJoining} of them while the activation's strand waited at a join"]
    unless w.cover.drifted.isEmpty && w.cover.followed > 0 do
      ps := ps ++ [s!"the first case, {name}: {w.cover.followed} arrivals have each version follow the store, " ++
        s!"these do not: {w.cover.drifted.toList}"]
    notes := notes ++ [s!"states: the first concurrent case, {name}: each version follows the store at " ++
      s!"{w.cover.followed} arrivals decided"]
    notes := notes ++ [s!"states: the first concurrent case, {name}: another source's step decided to leave " ++
      s!"an activation's state untouched {w.cover.untouched} times, {w.cover.untouchedJoining} of them " ++
      s!"while its strand waited at a join, {w.cover.touched.size} not"]
    unless w.cover.arrivals == w.seen && w.seen == (arrivalSteps sms).length do
      ps := ps ++ [s!"the first case, {name}: the monitor decided {w.cover.arrivals} arrivals, the machine " ++
        s!"reports {w.seen}, the model reads {(arrivalSteps sms).length}"]
    if let some why := disagreement failures (FirstCaseStates.walkCovers firstCaseSym sms) then
      ps := ps ++ [s!"the first case, {name}: {why}"]
  for (name, sym, second, expect) in firstCaseControls do
    let (ms, sms) :=
      if second then (secondWatchedMachines, FirstCaseStates.secondMachines)
      else (firstWatchedMachines, FirstCaseProbe.firstMachines)
    let failures := (watchMachines (firstCaseOf sym referentBinding) ms).cover.failures.toList
    for (at_, what) in expect do
      unless FirstCaseStates.foundAt failures at_ what do
        ps := ps ++ [s!"the first case with {name}: the monitor reports no failure at {at_} with {what}: {failures}"]
    if let some why := disagreement failures (FirstCaseStates.walkCovers sym sms) then
      ps := ps ++ [s!"the first case with {name}: {why}"]
  -- The root context's state keeps the object's state root after its atomic
  -- statement: the started context's write in its own statement changes a
  -- place that state reads, which `SymRun.others` does not allow.
  let kept := (watchMachines (firstCaseOf FirstCaseStates.noLeave referentBinding) firstWatchedMachines).cover.touched.toList
  unless kept.any (fun t => (t.splitOn "which activation ([], 0) reads at main").length > 1) do
    ps := ps ++ [s!"the first case with no scope end: the untouched check reports no step of the started context " ++
      s!"that changes what the root context's state reads: {kept}"]
  notes := notes ++ [s!"states: the first case with no scope end: the untouched check reports {kept.length} steps, the first {kept.head?}"]
  -- The same code's state root is no longer the object's version once the
  -- started context wrote it, and no reference parameter's row excuses that.
  for ms in [firstWatchedMachines, secondWatchedMachines] do
    let drifted := (watchMachines (firstCaseOf FirstCaseStates.noLeave referentBinding) ms).cover.drifted.toList
    unless drifted.any (·.startsWith "main at") do
      ps := ps ++ [s!"the first case with no scope end: no version of main is reported to leave the store: {drifted}"]
    notes := notes ++ [s!"states: the first case with no scope end: {drifted.length} arrivals have a version " ++
      s!"that does not follow the store, the first {drifted.head?}"]
  -- Roots placed by their binding alone: the object's state is not where the
  -- binding `value@..^` is, which holds nothing.
  let unplaced := (watchMachines (firstCaseOf firstCaseSym fun _ => none) firstWatchedMachines).cover.failures.toList
  unless FirstCaseStates.foundAt unplaced "" "^ does not hold" do
    ps := ps ++ [s!"the first case with no referent placement: the monitor reports no failure at a referent root: {unplaced}"]
  if let some why := disagreement unplaced
      (FirstCaseStates.walkCovers firstCaseSym FirstCaseProbe.firstMachines fun _ => none) then
    ps := ps ++ [s!"the first case with no referent placement: {why}"]
  -- The witness keeps the content of the object's state root's version,
  -- a version with no cases, in its table of those and not among the values
  -- of its own.
  let atomicPt := FirstCaseProbe.sp "main" [1, 0, 2, 0, 0]
  match firstWatchedMachines with
  | [] => ps := ps ++ ["the first case: no machine"]
  | m :: rest =>
    match watchUntil clean atomicPt m rest (startWatch clean m (Watch.initial clean)) with
    | none => ps := ps ++ [s!"the first case: no arrival at {atomicPt.pos}"]
    | some w =>
      let ver := (clean.targets[SPt.of atomicPt]?).bind fun t =>
        t.state.rootVer (referentName (binderName "value" [1, 0, 2, 0]))
      match ver, w.cover.acts.lookup ([], 0) with
      | some v, some wit =>
        unless (wit.base.lookup v).isSome && (wit.own.lookup v).isNone do
          ps := ps ++ [s!"the first case: the witness at {atomicPt.pos} has the object's state version {v} " ++
            s!"in base {wit.base.map (·.1)}, own {wit.own.map (·.1)}"]
      | _, _ => ps := ps ++ [s!"the first case: no witness or no state root at {atomicPt.pos}"]
  -- A relation's read of a reference's referent is placed where the
  -- reference points, not at the binding that holds the reference.
  let target : Place := ⟨.constant "q", []⟩
  let store : Store :=
    { roots := [(.binding ([], 0) "p", .ref target), (.constant "q", .owned (.int 64 false 7))], acts := [([], 0)] }
  let reads : List (String × String × Whitefoot.Ty × Bool) := [("x", "p^", Whitefoot.Ty.int .u64, false)]
  let placed := readRoots referentBinding (fun _ => store) store ([], 0) reads
  unless placed.length == 1 && placed.all (fun e => e.root == target.root && e.held.same (.owned (.int 64 false 7))) do
    ps := ps ++ ["a relation's read of `p^` is not the value where `p` points"]
  unless (readRoots (fun _ => none) (fun _ => store) store ([], 0) reads).isEmpty do
    ps := ps ++ ["a relation's read of `p^` is placed without a referent function"]
  return (ps, points, notes)

/-- What the state monitor decided over one case, as `monitor-totals.txt`
records it: the arrivals it decided, those that repeated the roots' contents
and witness of the arrival last decided at their point, the roots' contents
compared for each of `Fixture.kinds`, the facts evaluated for each of
`FactSource.all`, and the forms the joins carry decided. Each number is named
and a zero is left out. -/
def monitorRecord (cv : Cover) : String :=
  let numbers := [("arrivals", cv.arrivals), ("repeated", cv.again)] ++
    Fixture.kinds.map (fun k => (s!"contents by {k}", (cv.contents.lookup k).getD 0)) ++
    FactSource.all.map (fun k => (s!"facts from {k.text}", (cv.facts.lookup k).getD 0)) ++
    [("forms the joins carry", cv.carried)]
  "; ".intercalate (numbers.filterMap fun (name, n) => if n == 0 then none else some s!"{name} {n}")

/-- The differences between `monitor-totals.txt`, one line `<case>: <record>`
for each accept and run case of the fragment, sorted by case and separated by
blank lines, and what the monitor gives. It records the monitor's own output,
so a case's line changes only where the case, the model's rules or the step
limit `budget` do; a reported line is the one to record. -/
def recordProblems (recorded : String) (computed : List (String × String)) : List String :=
  let lines := (recorded.splitOn "\n").filter (!·.isEmpty)
  let given := computed.map fun (id, record) => s!"{id}: {record}"
  (given.filter (!lines.contains ·)).map ("monitor-totals.txt lacks the line the state monitor gives: " ++ ·) ++
    (lines.filter (!given.contains ·)).map ("monitor-totals.txt has a line the state monitor does not give: " ++ ·) ++
    (if lines.length == lines.eraseDups.length then [] else ["monitor-totals.txt repeats a line"])

def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do return ← RunChecks.HostRuns.main args
  let cases ← match ← Conformance.load with
    | .error why => throw (IO.userError why)
    | .ok cs => pure cs
  let listed := (← IO.FS.readFile "fragment-cases.txt").splitOn "\n"
    |>.map (fun l => ofChars (l.toList.filter (!·.isWhitespace)))
    |>.filter fun l => !l.isEmpty && !l.startsWith "#"
  let breakFree ← IO.FS.readFile "../tests/conformance/cases/ent5-pos-break-free-inner-return-kill.wf"
  let labelRepeated ← IO.FS.readFile "../tests/conformance/cases/reject-sysentry-label-repeated.wf"
  -- One entry a line, in name order: a new entry goes at its name's place.
  let mut problems : Array String := List.toArray <| []
    ++ armScopeEndProbeProblems
    ++ callAtLoopEndProblems
    ++ declaredTypeProbeProblems
    ++ (← Modules.Runs.declarationProblems cases)
    ++ headerPartChecks.flatMap (·.1)
    ++ headerWritesProbeProblems breakFree
    ++ joinProbeProblems
    ++ OwnFixture.EntryArguments.labelRepeatedProblems labelRepeated
    ++ matchCornerProbeProblems
    ++ matchProbeProblems
    ++ monitorProbeProblems
    ++ payloadValueProblems
    ++ rebindingProblems
    ++ referenceMatchProblems
    ++ referentRootProbeProblems
    ++ repeatedEdgeProblems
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
  let mut records : List (String × String) := []
  -- What the state monitor decided over every case: the cases it ran,
  -- arrivals, those that repeated an arrival decided before, contents by the
  -- transfer that made each version, and facts by STATE-2's row.
  let mut monitored := 0
  let mut arrivals := 0
  let mut again := 0
  let mut contents : List (String × Nat) := []
  let mut facts : List (FactSource × Nat) := []
  let mut carried := 0
  let mut sources := 0
  -- The points at which the conditions of `CodeFormed` were decided,
  -- and how long deciding them took.
  let mut premisePoints := 0
  let mut formedHeaders := 0
  let mut summarized := 0
  let mut headers := 0
  let mut listings := 0
  let mut premiseMs := 0
  let mut formationJudged := 0
  let mut formationMs := 0
  for id in listed do
    unless cases.any (·.id == id) do
      problems := problems.push s!"{id}: listed in fragment-cases.txt but not in the manifest"
  for item in cases do
    let id := item.id
    unless listed.contains id do continue
    let kind := item.kind
    unless kind == "run" || kind == "accept" do continue
    let bytes := (← IO.FS.readBinFile s!"../tests/conformance/cases/{id}.wf").toList.map (·.toNat)
    match judgeRecord .source bytes with
    | .derived tree _ =>
      let c := Case.of tree
      let premisesStarted ← IO.monoMsNow
      let (premiseFails, points) := c.premises ()
      premisePoints := premisePoints + points
      formedHeaders := formedHeaders + c.formedHeaders.1
      summarized := summarized + c.formedHeaders.2
      headers := headers + c.headers
      listings := listings + c.listings
      for f in premiseFails do
        problems := problems.push s!"{id} ({kind}): a condition of CodeFormed does not hold: {f}"
      premiseMs := premiseMs + ((← IO.monoMsNow) - premisesStarted)
      let formationStarted ← IO.monoMsNow
      let (unformed, judged) := c.formation ()
      formationJudged := formationJudged + judged
      for f in unformed do
        problems := problems.push s!"{id} ({kind}): acceptance refuses an invariant as not formed [REL-5]: {f}"
      formationMs := formationMs + ((← IO.monoMsNow) - formationStarted)
      for (_, os) in c.rels do
        for o in os do
          written := written.push (id, o.written)
          match o.written.formation with
          | .ok () => pure ()
          | .error why => problems := problems.push s!"{id} ({kind}): {o.key} is not formed: {why}"
      let started ← IO.monoMsNow
      let (o, w) := watchRun c
      records := records ++ [(id, monitorRecord w.cover)]
      let o := Ending.of o
      times := times.push (s!"{id} ({o.kept})", (← IO.monoMsNow) - started)
      if w.cover.arrivals > 0 then monitored := monitored + 1
      arrivals := arrivals + w.cover.arrivals
      if w.cover.arrivals != w.seen then
        problems := problems.push
          s!"{id} ({kind}): the state monitor decided {w.cover.arrivals} arrivals, the machine reports {w.seen}"
      again := again + w.cover.again
      contents := addCounts contents w.cover.contents
      facts := addCounts facts w.cover.facts
      carried := carried + w.cover.carried
      sources := sources + w.cover.sources
      for f in w.cover.failures do
        problems := problems.push s!"{id} ({kind}): STATE-1 does not hold at an arrival: {f}"
      for f in w.cover.drifted do
        problems := problems.push s!"{id} ({kind}): a version does not follow the store: {f}"
      for (_, os) in c.rels do
        for r in os do
          if w.evaluated[r.index]?.getD false then
            evaluated := evaluated.push s!"{id} {r.key}"
          instances := instances.push (r.written.place, w.instances[r.index]?.getD 0)
      for f in w.failures do
        problems := problems.push s!"{id} ({kind}): {f}"
      if kind == "run" then
        runCases := runCases + 1
        let expected := item.exit.getD 0
        match o.value.bind Fixture.resultStatus with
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
  for (id, _) in TypeProbe.notProbed do
    unless cases.any (·.id == id) do
      problems := problems.push s!"{id}: a case listed as not probed is not in the manifest"
  IO.println s!"probes: {TypeProbe.notProbed.length} cases of part L3 are listed as not probed"
  let a ← Kernel.Modules.Runs.sectionA cases
  IO.println (s!"runs, section A: {a.roots} case roots with a graph record: {a.rejected} rejected by graph " ++
    s!"formation with their rules, {a.formed} formed with their records, {a.outside} outside; " ++
    s!"lib/std judged")
  let c ← Kernel.Modules.Runs.sectionC cases
  IO.println (s!"runs, section C: {c.checked} module probes agree with the manifest, " ++
    s!"{c.constructed} constructed probe outside the manifest")
  let (l6Problems, l6Counts) ← Kernel.CallRuns.l6Pass listed cases
  IO.println l6Counts
  problems := problems ++ a.problems ++ c.problems ++ l6Problems
  let caseProblems := checkCases cases
  IO.println (s!"runs: {Probe.Cases.all.length - caseProblems.size} of {Probe.Cases.all.length} " ++
    s!"transcribed cases of chapter 12 agree with the manifest")
  problems := problems ++ caseProblems
  let (ownProblems, agree) := checkOwnershipCases cases
  let transcribed := OwnFixture.cases.filter (·.id.isSome)
  IO.println s!"runs: {agree} of {transcribed.length} cases transcribed for part L4 agree with the specification's verdicts"
  let (readProblems, readAgree) ← checkReadCases cases
  IO.println (s!"runs: {readAgree} of {Kernel.ReadBodies.Fixtures.ownCases.length} cases of chapter 7 read from " ++
    "their own files agree with the specification's verdicts")
  problems := problems ++ ownProblems ++ readProblems
  IO.println (s!"states: the state monitor ran {monitored} cases of the {runCases + acceptCases} run and " ++
    s!"accept cases run; STATE-1 decided at {arrivals} arrivals, {again} of them the same roots' contents " ++
    s!"and witness as the arrival last decided at their point")
  IO.println ("states: roots' contents compared, by the transfer that made the version: " ++
    ", ".intercalate (Fixture.kinds.map fun k => s!"{k} {(contents.lookup k).getD 0}"))
  IO.println ("states: facts evaluated, by STATE-2's row: " ++
    ", ".intercalate (FactSource.all.map fun k => s!"{k.text} {(facts.lookup k).getD 0}") ++
    s!"; forms the joins carry decided: {carried}; reads compared with what the state records of their " ++
      s!"reference: {sources}")
  IO.println (s!"states: the conditions of CodeFormed decided at {premisePoints} points of the " ++
    s!"{runCases + acceptCases} cases' symbolic codes in {premiseMs} ms: each code's order, each point's " ++
    "transfer formed in the states before it, and each point's state well formed; " ++
    s!"{listings} inputs of {headers} loop headers judged against their lists of writes")
  IO.println (s!"states: formation judged at {formedHeaders} loop headers, {summarized} with a rebound reference summary")
  if formedHeaders == 0 then
    problems := problems.push "no loop header's formation was judged"
  IO.println (s!"states: {headerPartChecks.length} header probes, {(headerPartChecks.map (·.2.1)).sum} loop headers, " ++
    s!"{(headerPartChecks.map (·.2.2.1)).sum} inputs, {(headerPartChecks.map (·.2.2.2)).sum} single omissions checked with rebuilt inputs")
  IO.println (s!"states: the formation of {formationJudged} invariants' relations judged in the states they " ++
    s!"are read in, in {formationMs} ms")
  if formationJudged == 0 then
    problems := problems.push "no invariant's formation was judged in a state"
  if monitored != runCases + acceptCases then
    problems := problems.push
      s!"the state monitor ran {monitored} cases, not the {runCases + acceptCases} run and accept cases run"
  problems := problems ++
    (recordProblems (← IO.FS.readFile "monitor-totals.txt") records).toArray
  let heapFile := "../tests/programs/heap_run.wf"
  let heapBytes := (← IO.FS.readBinFile heapFile).toList.map (·.toNat)
  if heapBytes != thirdCaseBytes then
    problems := problems.push s!"{heapFile}: bytes differ from thirdCaseBytes"
  match judgeRecord .source heapBytes with
  | .derived tree _ =>
    unless Tree.same tree thirdCaseTree do
      problems := problems.push s!"{heapFile}: derived tree differs from thirdCaseTree"
  | _ => problems := problems.push s!"{heapFile}: the syntactic stages reject it"
  -- The first concurrent case (`Whitefoot/FirstCase.lean`): the file's bytes
  -- are the statement's literal bytes, the tree the syntactic stages derive
  -- from them its literal tree, and its code ends with status 0.
  let firstFile := "../tests/programs/bound_context_block_end.wf"
  let firstBytes := (← IO.FS.readBinFile firstFile).toList.map (·.toNat)
  if firstBytes != firstCaseBytes then
    problems := problems.push s!"{firstFile}: its bytes are not those of firstCaseLines (Whitefoot/FirstCase.lean)"
  match judgeRecord .source firstBytes with
  | .derived tree _ =>
    unless Tree.same tree firstCaseTree do
      problems := problems.push s!"{firstFile}: its derivation tree is not firstCaseTree (Whitefoot/FirstCase.lean)"
  | _ => problems := problems.push s!"{firstFile}: the syntactic stages reject it"
  match Kernel.run firstCaseCode firstCaseEnv with
  | .ended [(.owned v)] _ =>
    if v == exitStatusValue 0 then
      IO.println s!"runs: {firstFile}, the first concurrent case, ends with status 0"
    else problems := problems.push s!"{firstFile}: firstCaseCode ends with another status"
  | _ => problems := problems.push s!"{firstFile}: firstCaseCode does not end with a status"
  -- The relay case (`Whitefoot/RelayCase.lean`): the same three checks, its
  -- code ending with status 7.
  let relayFile := "../tests/conformance/cases/share-pos-guard-progress-through-relay.wf"
  let relayFileBytes := (← IO.FS.readBinFile relayFile).toList.map (·.toNat)
  if relayFileBytes != relayBytes then
    problems := problems.push s!"{relayFile}: its bytes are not those of relayLines (Whitefoot/RelayCase.lean)"
  match judgeRecord .source relayFileBytes with
  | .derived tree _ =>
    unless Tree.same tree relayTree do
      problems := problems.push s!"{relayFile}: its derivation tree is not relayTree (Whitefoot/RelayCase.lean)"
  | _ => problems := problems.push s!"{relayFile}: the syntactic stages reject it"
  match Kernel.run relayCode firstCaseEnv with
  | .ended [(.owned v)] _ =>
    if v == exitStatusValue 7 then
      IO.println s!"runs: {relayFile}, the relay case, ends with status 7"
    else problems := problems.push s!"{relayFile}: relayCode ends with another status"
  | _ => problems := problems.push s!"{relayFile}: relayCode does not end with a status"
  -- The first case of automatic overlap (`Whitefoot/OverlapCase.lean`): the
  -- same comparisons of bytes and tree, and its code with its site ends with
  -- status 0 under the choice that overlaps nothing and under the one that
  -- takes the site.
  let overlapFile := "../tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf"
  let overlapFileBytes := (← IO.FS.readBinFile overlapFile).toList.map (·.toNat)
  if overlapFileBytes != overlapCaseBytes then
    problems := problems.push s!"{overlapFile}: its bytes are not those of overlapCaseLines (Whitefoot/OverlapCase.lean)"
  match judgeRecord .source overlapFileBytes with
  | .derived tree _ =>
    unless Tree.same tree overlapCaseTree do
      problems := problems.push s!"{overlapFile}: its derivation tree is not overlapCaseTree (Whitefoot/OverlapCase.lean)"
  | _ => problems := problems.push s!"{overlapFile}: the syntactic stages reject it"
  for (choice, env) in [("in order", ({} : Env)), ("taking its site", overlapTaken)] do
    match Kernel.run overlapCaseCode env with
    | .ended [(.owned v)] _ =>
      if v == exitStatusValue 0 then
        IO.println s!"runs: {overlapFile}, the first case of automatic overlap, ends {choice} with status 0"
      else problems := problems.push s!"{overlapFile}: overlapCaseCode ends {choice} with another status"
    | _ => problems := problems.push s!"{overlapFile}: overlapCaseCode does not end {choice} with a status"
  -- The second whole program (`Whitefoot/SecondCase.lean`): the same
  -- comparisons of bytes and tree, and its code ends with status 0.
  let secondFile := "../tests/conformance/cases/op4-pos-subscript-bound-by-caller-requirement.wf"
  let secondFileBytes := (← IO.FS.readBinFile secondFile).toList.map (·.toNat)
  if secondFileBytes != secondCaseBytes then
    problems := problems.push s!"{secondFile}: its bytes are not those of secondCaseLines (Whitefoot/SecondCase.lean)"
  match judgeRecord .source secondFileBytes with
  | .derived tree _ =>
    unless Tree.same tree secondCaseTree do
      problems := problems.push s!"{secondFile}: its derivation tree is not secondCaseTree (Whitefoot/SecondCase.lean)"
  | _ => problems := problems.push s!"{secondFile}: the syntactic stages reject it"
  match Kernel.run secondCaseCode firstCaseEnv with
  | .ended [(.owned v)] _ =>
    if v == exitStatusValue 0 then
      IO.println s!"runs: {secondFile}, the second whole program, ends with status 0"
    else problems := problems.push s!"{secondFile}: secondCaseCode ends with another status"
  | _ => problems := problems.push s!"{secondFile}: secondCaseCode does not end with a status"
  -- Programs that call supplied and host functions, transfer to themselves or
  -- return a call in a result list (`Fixtures/CallForms.lean`).
  for name in CallForms.caseNames do
    match cases.find? (·.id == name) with
    | none => problems := problems.push s!"calls: {name}: the manifest has no such case"
    | some expect =>
      let status := expect.exit.getD 0
      let text ← IO.FS.readFile s!"../{expect.source}"
      let found := CallForms.caseProblems name text status
      if found.isEmpty then IO.println s!"runs: {name}, with its supplied and host calls, ends with status {status}"
      problems := problems ++ found.toArray
  let (firstProblems, firstPoints, firstNotes) := firstCaseProblems
  IO.println (s!"states: the conditions of CodeFormed decided at {firstPoints} points of the " ++
    "first concurrent case's symbolic code, which both schedules run")
  for note in firstNotes do
    IO.println note
  IO.println (s!"states: the state monitor over both schedules of the first concurrent case: " ++
    s!"{firstProblems.length} problems")
  problems := problems ++ firstProblems.toArray
  if problems.isEmpty then
    return 0
  -- Piped standard output is buffered and standard error is not: flushing
  -- first keeps the problems last, where the end of the output is read.
  (← IO.getStdout).flush
  for p in problems do
    IO.eprintln p
  IO.eprintln s!"runs: {problems.size} problems"
  return 1
