module

public import Whitefoot.ReadProgram.Checks

/-!
# A program's report

What `lake exe reader` prints of a program, from the one list of checks
(`readerChecks`): the forms that were not read, whether the build selects an
entry, and each failing check with its rule, its place and what is not met.

`reader` computes a program's reading anew for each of its fields. `readOnce`
gives the same list from one reading, and `readOnce_checks` proves the two
equal.
-/

@[expose] public section


namespace Kernel.ReadProgram

/-- The reader whose answers for one program come from its reading `r`, with
`done` in the place of whether the reading is complete. -/
def readerOf (g : Given) (std : Modules.DirId) (r : Parallel) (done : Bool) : Reader :=
  -- one input and one derivation for every obligation
  let input := r.input
  let derive := localDerives r.built r.outer r.code.base.params input
  { readable p := decide (p.stdRoot = std) && done && hostRecords p && selectedComposition g p
    invariantFailures _ := r.built.invariantFailures ++ (r.memberFailures.getD []) ++ r.contractFailures
    source _ := r.code.base.source
    params _ := r.code.base.params
    sites _ := r.code.sites
    modules := typedProgram g
    selectedEntry := g.entry
    moduleParams := g.modules
    fuel _ := g.fuel
    select := selectReport
    judgments := chapter6Judgments g.modules g.types
    Request := L3.NominalDemand
    instances := checks g
    suppliedDecl := suppliedByBuild std
    typing _ := r.typing
    OverlapPlace := SitePlace
    judges _ := r.judges
    views _ := r.views
    certified _ := r.certified
    setting _ := r.input.chapterSetting
    stateParams _ := r.params
    derives _ := derive
    history _ := ValidityDigest.ofTrace
    BodyTy := Ty
    bodyTyEq := Ty.decEq
    cells _ := r.calls.cells
    bodies _ := r.calls.points.bodies.prog
    ownType _ := MT.ownedTy?
    answers _ := r.proves
    bodyTypes _ := r.built.typeSys
    Clause := RelClause
    clauseReads := inferInstanceAs (ContractReads RelClause)
    functions _ := r.calls.functions
    nodeStates _ := r.calls.nodeStates
    layout _ := r.calls.points.layout r.built r.outer
    declaration _ := declarationOf? r.built r.outer r.input.chapterSetting some
    hostArguments _ := r.hostRoots
    inputTy _ := r.inputType }

/-- Whether a reading is complete, as `complete` says of a program. -/
def readDone (read : Except (List ReadBodies.UnreadForm) Parallel) : Bool :=
  read.toOption.any fun r => r.unread.isEmpty && r.memberFailures.isSome &&
    certificatesRead r.built r.outer r.code.base.params &&
    (r.declarationsFit && (r.referencesFit && (r.repeatableAbsent && r.entryRead)))

/-- The reading a report is made from: the program's, or, where a body was
not read, what `project` gives in its place. -/
def readingOf (g : Given) (p : SourceProgram) (read : Except (List ReadBodies.UnreadForm) Parallel) : Parallel :=
  match read with
  | .ok r => r
  | .error _ => project g p

theorem readingOf_read (g : Given) (p : SourceProgram) : readingOf g p (readParallel g p) = project g p := by
  cases h : readParallel g p with
  | error e => rfl
  | ok r => simp only [readingOf, project, h]

/-- A program's checks over one reading of it. -/
def readOnce (g : Given) (p : SourceProgram) (read : Except (List ReadBodies.UnreadForm) Parallel) : List Check :=
  readerChecks (readerOf g p.stdRoot (readingOf g p read) (readDone read)) p

theorem readDone_complete (g : Given) (p : SourceProgram) : readDone (readParallel g p) = complete g p := by
  unfold readDone complete
  rfl

/-- The checks over one reading of a program are the checks its acceptance is
defined by (`checksPass`). -/
theorem readOnce_checks (g : Given) (p : SourceProgram) :
    readOnce g p (readParallel g p) = readerChecks (reader g p.stdRoot) p := by
  unfold readOnce
  rw [readingOf_read, readDone_complete]
  dsimp only [readerChecks, Reader.symbolic, readerOf, reader, Parallel.derive] <;> rfl

/-! ## What was not read -/

/-- The forms of a program that were not read, each with its site where one is
known. That the build selects no entry is told apart (`hasEntry`). -/
def unreadForms (read : Except (List ReadBodies.UnreadForm) Parallel) : List (String × Option Modules.Site) :=
  match read with
  | .error es => es.map fun e => (reprStr e.form, e.site)
  | .ok r => (r.unread.filter (·.form != .unselectedEntry)).map fun u => (reprStr u.form, some u.site)

/-- Whether the build selects an entry the program gives. -/
def hasEntry (g : Given) (p : SourceProgram) : Bool := (entryOf g (typedProgram g p)).isSome

/-- The parts of a whole reading beside its forms and its entry, each with
whether it is there. Where no entry is selected none has a first point. -/
def readingParts (g : Given) (p : SourceProgram) (read : Except (List ReadBodies.UnreadForm) Parallel) : List (String × Bool) :=
  match read with
  | .error _ => []
  | .ok r =>
    [("the members' contracts", r.memberFailures.isSome),
     ("the certificates", certificatesRead r.built r.outer r.code.base.params),
     ("the declarations", r.declarationsFit), ("the references", r.referencesFit),
     ("the absence of repeatable functions", r.repeatableAbsent),
     ("the entry's first point", !hasEntry g p || r.entryRead),
     ("the host's records", hostRecords p)]

/-! ## Places -/

/-- A place in the program's records, and whether the finding stands exactly
there or somewhere in it. -/
structure Location where
  site : Modules.Site
  exact : Bool
  deriving Repr

/-- The place of a finding: a site as it is, and a point or a node by the
statement it is of, or by the function's declaration where it is of none. -/
def locate (g : Given) (p : SourceProgram) (r : Parallel) : Spot → Option Location
  | .unknown => none
  | .record site => some { site, exact := true }
  | .point q => statement q.fn q.pos
  | .node i j => (r.calls.points.sourcePoint i j).bind fun pt => statement pt.fn pt.pos
  | .nodeOf fn j =>
    (r.calls.points.sourcePoint (r.calls.points.bodies.parts.findIdx (·.1 == fn)) j).bind fun pt => statement fn pt.pos
where
  statement (fn : String) (pos : SPos) : Option Location :=
    match (r.code.base.source.fn? fn).bind fun f => stmtAt f.body pos with
    | some s =>
      let span := ReadRecords.nodeSpan ([], "") s
      (originOf g p span.start span.stop).map fun o => { site := o.2, exact := false }
    | none => (r.built.callable? fn).map fun c => { site := c.site, exact := false }

/-! ## The report -/

/-- What the checks give a program. A program with no entry is judged by every
check but the one that asks for the entry. -/
inductive Result where
  | accepted
  | refused
  | noVerdict
  /-- No check but the one that asks for the entry finds anything. -/
  | noEntry
  deriving Repr, DecidableEq

/-- A failing check with what it finds. -/
structure Failed where
  name : String
  found : List Finding
  deriving Repr

/-- What is reported of a program beside its checks. -/
structure Reading where
  entry : Bool
  unread : List (String × Option Modules.Site)
  absent : List String
  deriving Repr

def readingReport (g : Given) (p : SourceProgram) (read : Except (List ReadBodies.UnreadForm) Parallel) : Reading where
  entry := hasEntry g p
  unread := unreadForms read
  absent := ((readingParts g p read).filter (!·.2)).map (·.1)

/-- Whether the failing check `name` withholds a verdict, rather than refusing
the program. -/
def withholds (name : String) : Bool := name == readingCheck || name == completenessCheck

/-- The failing checks a report gives. What follows the syntax reads the
records, so nothing after a syntactic refusal is given, and nothing is judged
of a program a form of which was not read. -/
def reported (r : Reading) (failed : List Failed) : List Failed :=
  match failed.find? (·.name == syntaxCheck) with
  | some f => [f]
  | none =>
    if r.unread.isEmpty && r.absent.isEmpty then failed.filter fun f => r.entry || f.name != readingCheck
    else failed.filter (·.name == readingCheck)

def resultOf (r : Reading) (failed : List Failed) : Result :=
  let failed := reported r failed
  if failed.any fun f => !withholds f.name then .refused
  else if !failed.isEmpty then .noVerdict
  else if r.entry then .accepted else .noEntry

/-- The failing check a report names first: the first that refuses, or where
none does the first that withholds a verdict. -/
def firstFailed (r : Reading) (failed : List Failed) : Option Failed :=
  let failed := reported r failed
  failed.find? (fun f => !withholds f.name) <|> failed.head?

/-- A finding's rule as a report gives it. -/
def Finding.rule (f : Finding) : String :=
  match f.cls with
  | some _ => "outside the model"
  | none => if f.rules.isEmpty then "none named" else "/".intercalate f.rules

/-- Only a failed local certificate needs the detailed judgment. Replay it
with the same entering state and products to distinguish the failing step
from a target that remains unproved after all steps pass. -/
def explainCertificate (r : Parallel) (f : Finding) : Finding := Id.run do
  unless f.rules == ["PRF-1", "REL-6"] do return f
  let .point q := f.spot | return f
  let prm := r.code.base.params
  let c := srcCode prm r.params r.code.base.source
  let .invariant p acts inv _ := SymCode.into c q | return f
  let some st := stateAt c r.derive p | return f
  let ob := Obligation.holds .localInvariant inv.proofOffset (.rel inv.rel) inv.certificate
  let result := localResult r.built r.outer prm r.input (st.applyAll acts) ob
  if result.passed then return f
  match result.failure with
  | some e => return { f with rules := [e.rule], what := if e.deletesSteps then "redundant certificate" else f.what }
  | none => return if result.stepsPassed then { f with rules := ["REL-6"] } else f

/-- The whole report of a program, each check evaluated once. -/
def report (g : Given) (p : SourceProgram) : Result × Reading × List Failed :=
  let read := readParallel g p
  let r := readingReport g p read
  let given := readingOf g p read
  let failed := ((readOnce g p read).map fun c =>
    let found := (c.failures ()).map (explainCertificate given)
    ({ name := c.name, found } : Failed)).filter (!·.found.isEmpty)
  (resultOf r failed, r, reported r failed)

end Kernel.ReadProgram
