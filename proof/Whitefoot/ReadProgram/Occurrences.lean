module

public import Whitefoot.ReadProgram.LocalProofs
public import Whitefoot.QuerySites
public import Whitefoot.ReadProgram.Calls
public import Whitefoot.ReadBodies.Launches
public import Whitefoot.ReadBodies.Releases
public import Whitefoot.ReadBodies.Unread
public import Whitefoot.ViewsAgree
public import Whitefoot.StateSourceCode

/-! # The ownership input and reference facts at a recorded call -/

@[expose] public section


namespace Kernel.ReadProgram

local instance : DecidableEq Ty := Ty.decEq

/-- A supplied signature has no declaration tree. Its static row ends
at the first selection that depends on the actual arguments. -/
def externalRow (I : ChapterInput) (f : Fn Ty RelClause) (e : Entry) :
    Option Kernel.RowEntry := do
  let p ← f.boundary.params.find? (·.name == e.root)
  let mut t := p.type
  let mut steps : List RowStep := []
  for s in staticSteps e.steps do
    let step ← locationStep I (fun _ => none) t s
    match step with
    | .field i => steps := steps ++ [.field i]
    | .payload k i => steps := steps ++ [.payload k i]
    | .measure m => steps := steps ++ [.measure m]
    | _ => none
    t ← l3Step I.inv t s
  return ⟨if e.cat == .writes then .writes else .reads, ⟨e.root, steps⟩⟩

/-- A settling state's authority belongs to the module declaring its
type. Resolve both modules before comparing them, including for PRE-2
bodies whose declarations live under the standard library root. -/
def Built.atomicModules (b : Built) (fn : String) (pos : SPos) (k : Nat) :
    Option (Modules.ModId × Modules.ModId) := do
  let c ← b.callable? fn
  let .decl writer _ := c.inst.fn | none
  let handle ← b.handleAt fn pos k
  let .named id _ _ _ ← b.relationInput.cells.state handle | none
  let .decl owner _ := id.toRef b.parts.raw.stdRoot | none
  return (writer, owner)

def bodyInputs (b : Built) (o : Outer) (prm : RowParams) (I : ChapterInput) :
    Option (ReadBodies.Inputs Ty) := do
  -- An invalid installation is an incomplete reading, even for unused constants.
  guard ((prm.installed b.source).length == (prm.constants b.source).length)
  let parts := b.parts
  let sigs ← (functionsOf b o (fun _ => none)).mapM fun f => do
    if let some d := b.source.fnDecl? f.name then
      let c ← b.callable? f.name
      let sig ← ReadBodies.signatureOf parts.given.modules parts.given.types parts.raw I c.inst d
      return (f.name, sig)
    let row ← f.boundary.row.mapM (externalRow I f)
    let sig : Body Ty :=
      { params := f.boundary.bodyParams, results := f.boundary.results, row
        host := if f.host then some ⟨f.name, f.boundary.waits⟩ else none }
    return (f.name, sig)
  return { prm, src := b.source, tc := I.cells, types := b.types, sigs, atomicModules := b.atomicModules
           windowRow := fun n => (o.app? n).any fun (a, s) => (windowRow? a s).isSome }

structure Points where
  bodies : ReadBodies.ReadBodies Ty
  code : SiteCode

/-- Retain each ownership reader failure at its original record span.
A missing signature has no statement, so use its declaration site. -/
def readPointsChecked (b : Built) (o : Outer) (sites : List SourceSite) :
    Except (List ReadBodies.UnreadForm) Points := do
  let prm := rowInputs b o (selectedOf b)
  let some inp := bodyInputs b o prm (chapterInput b o prm) |
    throw [{ fn := "", site := some (programSite b.parts.raw), form := .form "unread body signature" }]
  let result := if sites.isEmpty then ReadBodies.readBodies inp else ReadBodies.readLaunched inp sites
  let bodies ← result.mapError fun failures => failures.map fun u =>
    let site := (u.span b.source).bind fun (a, z) => b.origin a z
    { fn := u.fn, site := site <|> (b.callable? u.fn).map (·.site), form := u.why }
  return ⟨bodies, ⟨⟨b.source, bodies.params inp.tc prm⟩, sites⟩⟩

def readPoints (b : Built) (o : Outer) (sites : List SourceSite) : Option Points :=
  (readPointsChecked b o sites).toOption

def Points.layout (ps : Points) (b : Built) (o : Outer) : PointLayout SourcePt :=
  pointLayout b o fun pt => (ps.code.nodeOf ps.bodies pt).map Prod.snd

/-- All subnodes of a source point share its incoming symbolic state.
The state answer judgment itself restricts which symbols are available. -/
def Points.sourcePoint (ps : Points) (fn j : Nat) : Option SourcePt :=
  ps.code.sourceAtNode ps.bodies fn j

theorem Points.same (ps : Points) {pt : SourcePt} {i j : Nat}
    (node : ps.code.nodeOf ps.bodies pt = some (i,j)) :
    (ps.sourcePoint i j).map SPt.of = some (SPt.of pt) := by
  unfold SiteCode.nodeOf at node
  obtain ⟨⟨a,b⟩,_,node⟩ := Option.bind_eq_some_iff.mp node
  obtain ⟨back,h,node⟩ := Option.bind_eq_some_iff.mp node
  obtain ⟨_,ok,node⟩ := Option.bind_eq_some_iff.mp node
  cases node
  change ps.code.sourceAtNode ps.bodies _ _ = some back at h
  unfold guard at ok
  split at ok
  · rename_i eq
    rw [sourcePoint, h]
    exact congrArg some (beq_iff_eq.mp eq)
  · cases ok

/-- The actual lookup supplied to the answer reader. -/
theorem Points.stateAt {A : Type} (ps : Points) (states : List (SPt × A)) {pt : SourcePt} {i j : Nat}
    (node : ps.code.nodeOf ps.bodies pt = some (i,j)) :
    ((ps.sourcePoint i j).bind fun p => states.lookup (SPt.of p)) = states.lookup (SPt.of pt) := by
  obtain ⟨p,h,eq⟩ := Option.map_eq_some_iff.mp (ps.same node)
  simp [h,eq]

/-- A literal offset has no binding in Body.syms. Its value stays the
same at later uses of the captured position, even across assignments. -/
def literalCapture (part : ReadBodies.ReadBody Ty) (k : Sym) : Option Term := do
  let (_, _, a) ← part.captures.lookup k
  let [.leaf tok] := a.kids | none
  let .ok (.int bits signed z) := Kernel.literalValue tok | none
  return .lit bits signed z

/-- Ownership numbers its captures consecutively from zero. Reserve
the following numbers for entry parameters and then for argument sites.
A captured parameter can keep its spelling only at its entry version. -/
structure PositionFacts where
  positions : List (String × Sym)
  captures : List (Modules.Site × Sym)
  terms : List (Sym × Term)

def argumentTerm {σ : StateSetting} (st : State σ) (r : RecordBody) (i : Nat) (pos : SPos) :
    Modules.AtomW → Option Term
  | .lit text [.prim suffix] _ => do
    let (_, bits, signed) ← intSuffixes.find? (·.1 == suffix)
    return .lit bits signed (← ReadRecords.bodyInt text.toList)
  | .read ⟨x, [], _⟩ | .move ⟨x, [], _⟩ => do
    if let some key := (scopeAt r.fn pos).lookup x then
      return .name (← st.sourceNameOf key)
    let (.int bits signed, value) ← r.folded i x | none
    return .lit bits signed value
  | _ => none

/-- Whether a term is of type u64, the type of every offset [TYPE-12].
Only such a term can be compared with a position, whose value is a natural
number. -/
def offsetTyped {σ : StateSetting} (st : State σ) : Term → Bool
  | .lit bits signed _ => bits == 64 && !signed
  | .name x => ((st.names.lookup x).bind st.rootTyOf).any fun t => σ.sameTy t (σ.int 64 false)
  | _ => false

/-- The symbol of a call argument at its own site, past the captures of the
body and the entry parameters. -/
def argumentSymbol (part : ReadBodies.ReadBody Ty) (self : Boundary Ty RelClause) (a : Modules.AtomW) : Sym :=
  Sym.at (part.captures.length + self.valueParams.length + a.site.start)

/-- The terms of a statement's u64 arguments, by their symbols. An argument
of another type stands for no position, so it has no term here. -/
def argumentTerms (r : RecordBody) (part : ReadBodies.ReadBody Ty) (self : Boundary Ty RelClause)
    {σ : StateSetting} (state : SPos → Nat → Option (State σ)) (pos : SPos) (phase : Nat) : List (Sym × Term) :=
  match r.statement pos, state pos phase with
  | some (i, stmt), some st =>
    ((stmt.calls.flatMap (·.args)).filterMap fun (_, a) =>
      ((argumentTerm st r i pos a).filter (offsetTyped st)).map fun t => (argumentSymbol part self a, t)).reverse
  | _, _ => []

theorem argumentTerms_typed {r : RecordBody} {part : ReadBodies.ReadBody Ty} {self : Boundary Ty RelClause}
    {σ : StateSetting} {state : SPos → Nat → Option (State σ)} {pos : SPos} {phase : Nat} {k : Sym} {t : Term}
    (mem : (k, t) ∈ argumentTerms r part self state pos phase) :
    ∃ st, state pos phase = some st ∧ offsetTyped st t = true := by
  unfold argumentTerms at mem
  split at mem
  · rename_i st _ here
    obtain ⟨⟨_, _⟩, _, read⟩ := List.mem_filterMap.mp (List.mem_reverse.mp mem)
    dsimp only at read
    obtain ⟨u, kept, eq⟩ := Option.map_eq_some_iff.mp read
    cases eq
    exact ⟨st, here, (Option.filter_eq_some_iff.mp kept).2⟩
  · cases mem

/-- The symbols of the positions and of the captures at a point. -/
def pointSymbols (r : RecordBody) (part : ReadBodies.ReadBody Ty)
    (self : Boundary Ty RelClause) {σ : StateSetting} (state : SPos → Nat → Option (State σ))
    (pos : SPos) (phase : Nat) : List (String × Sym) × List (Modules.Site × Sym) := Id.run do
  let base := part.captures.length
  let defaults := (Modules.indexed self.valueParams).map fun (i, x) => (x, Sym.at (base + i))
  let mut positions : List (String × Sym) := []
  let mut captures : List (Modules.Site × Sym) := []
  let here := state pos phase
  for (k, p, ph, a) in part.captures do
    if p == pos && ph == phase then
      if let some site := r.built.siteOf a then captures := (site, k) :: captures
    if let some x := part.body.syms.lookup k then
      if self.valueParams.contains x && (state p ph).any (fun st => st.rootVer x == some (entryVerName x)) then
        if p == pos && ph == phase then positions := (x, k) :: positions
        else positions := positions ++ [(x, k)]
  if let some (i, stmt) := r.statement pos then
    for c in stmt.calls do
      for (_, a) in c.args do
        let k := argumentSymbol part self a
        captures := captures ++ [(a.site, k)]
        if let some st := here then
          if let some (.name x) := argumentTerm st r i pos a then
            if self.valueParams.contains x && st.names.lookup x == some x &&
                st.rootVer x == some (entryVerName x) then
              positions := (x, k) :: positions
  let missing := defaults.filter fun p => (positions.lookup p.1).isNone
  return (positions ++ missing, captures)

def positionFacts (r : RecordBody) (part : ReadBodies.ReadBody Ty)
    (self : Boundary Ty RelClause) {σ : StateSetting} (state : SPos → Nat → Option (State σ))
    (pos : SPos) (phase : Nat) : PositionFacts :=
  let symbols := pointSymbols r part self state pos phase
  ⟨symbols.1, symbols.2, argumentTerms r part self state pos phase⟩

/-- The term of a symbol among the captured operands: a saved argument, a
literal, or else the term its node's state gives. -/
def captureTerm (I : ChapterInput) (part : ReadBodies.ReadBody Ty)
    (j : Nat) (st : State I.chapterSetting) (facts : PositionFacts) (k : Sym) : Option Term :=
  facts.terms.lookup k <|> literalCapture part k <|> symTerm part.body j st k

/-- Literal endpoints are immutable captures. Each range is relative
to the previous run, including a run with a nonzero lower endpoint. -/
def literalSpan (n lo hi : Int) : Option Int :=
  if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ n then some (hi - lo) else none

theorem literalSpan_bounds {n lo hi size : Int} (h : literalSpan n lo hi = some size) :
    0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ n ∧ size = hi - lo ∧ 0 ≤ size ∧ size ≤ n := by
  unfold literalSpan at h
  split at h
  · cases h
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩ <;> omega
  · cases h

/-- A constant has no activation version. For a fixed extent, require the
ownership operand and the expanded declaration to agree on its type. -/
def constantProjection (I : ChapterInput) (body : Body Ty) (x : String) : Option (Term × MT) := do
  let t ← body.consts.lookup x
  let (.owned u, _) ← I.consts x | none
  if t = u then some (.name x, .owned t) else none

theorem constantProjection_origin {I : ChapterInput} {body : Body Ty} {x : String}
    {out : Term × MT} (h : constantProjection I body x = some out) :
    ∃ t k, body.consts.lookup x = some t ∧ I.consts x = some (.owned t, k) ∧
      out = (.name x, .owned t) := by
  unfold constantProjection at h
  obtain ⟨t, localTy, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ty, k⟩, declared, h⟩ := Option.bind_eq_some_iff.mp h
  cases ty with
  | owned u =>
    by_cases eq : t = u
    · subst u
      exact ⟨t, k, localTy, declared, by simpa using h.symm⟩
    · simp [eq] at h
  | ref | unread => cases h

/-- Walk declared fields and payloads in their actual layout order.
Only a type-fixed length can start this calculation. Never carry that
length across a slice, or replace a nonliteral capture by a new read. -/
def projectedLength (I : ChapterInput) (part : ReadBodies.ReadBody Ty)
    (st : State I.chapterSetting) (p : RPlace Ty) : Option Term := do
  let (base, mode) ← match p.root with
    | .constant x => constantProjection I part.body x
    | _ => rootTerm st p.root
  let mut t := base
  let mut ty : MT := mode
  let mut ranges := p.steps
  for step in p.steps do
    match step with
    | .field i =>
      let .owned u := ty | none
      let field ← (← I.inv.declOf u).fields[i]?
      let (ordinal, next) ← I.field ty field.name
      guard (ordinal == i)
      ty := next
      t := .field t field.name
    | .payload v i =>
      let variant ← (← I.tagged ty)[v]?
      let field ← variant.fields[i]?
      let (ordinal, next) ← I.payloadField ty variant.name field.name
      guard (ordinal == i)
      ty := next
      t := .payload t variant.name field.name
    | .range .. => break
    | _ => none
    ranges := ranges.drop 1
  let .lit 64 false n ← fixedLen I.chapterSetting ty t | none
  let mut size := n
  for step in ranges do
    let .range u lo hi := step | none
    let .owned current := ty | none
    guard (current == u)
    let .lit 64 false a ← literalCapture part lo | none
    let .lit 64 false b ← literalCapture part hi | none
    size ← literalSpan size a b
    ty := .owned (← rangeReference I.inv u)
  return .lit 64 false size

def captureObligation (I : ChapterInput) (part : ReadBodies.ReadBody Ty)
    (j : Nat) (st : State I.chapterSetting) (facts : PositionFacts) (q : Query Ty) : Option Obligation :=
  let term := captureTerm I part j st facts
  q.translate term part.body j st <|> match q with
    | .ltLen i p => cmpObligation .lt (term i) (projectedLength I part st p)
    | .leLen i p => cmpObligation .le (term i) (projectedLength I part st p)
    | _ => none

structure PointInputs where
  facts : Nat → PositionFacts
  raw : Nat → Query Ty → Bool
  flow : ReferenceFacts

def Points.inputs (ps : Points) (b : Built) (o : Outer) (I : ChapterInput) :
    RecordBody → ReadBodies.ReadBody Ty → Boundary Ty RelClause → Nat → PointInputs :=
  let prm := ps.code.base.params
  let c := srcCode prm (stateParams b o prm I) b.source
  let derive := localDerives b o prm I
  let states := statesOf c derive
  let heads := fun fn j => (ps.sourcePoint fn j).map fun pt => s!"L{pt.pos}"
  let atNode := fun fn j => (ps.sourcePoint fn j).bind fun pt => states.lookup (SPt.of pt)
  let basic := prOfStates derive heads ps.bodies.prog atNode
  fun r part self fn =>
    let state := fun pos phase => states.lookup (SPt.of { fn := r.fn.name, pos, phase })
    let table := part.points.map fun ((pos, ph), _) =>
      ((pos, ph), positionFacts r part self state pos ph)
    let facts := fun j => ((ps.sourcePoint fn j).bind fun pt =>
      table.lookup (pt.pos, pt.phase)).getD ⟨[], [], []⟩
    let candidate := fun j q => basic fn j q || (atNode fn j).any fun st =>
      (captureObligation I part j st (facts j) q).any (derive st)
    -- Storage questions require an occurrence at this node. A fixed
    -- length alone survives a move even when the storage does not.
    let raw := fun j q => candidate j q && match q with
      | .ltLen .. | .leLen .. | .ltPageCount .. | .pageFilled .. | .variant .. =>
        ArrivalValues.generated I.cells candidate part.body j q
      | _ => true
    letI := b.typeSys
    let flow := referenceFacts I.cells (fun j =>
      let atPoint := facts j
      let located := (ps.sourcePoint fn j).bind fun (pt : SourcePt) =>
        (r.statement pt.pos).map fun stmt =>
          r.positionEnv I part.body (entryState part.body) pt.pos stmt.1 atPoint.positions atPoint.captures
      let env := located.getD (TargetReading.ofState I part.body {} atPoint.positions [])
      ((env.overlap part.body (raw j)).withRow self).pr) part.body
    ⟨facts, raw, flow⟩

/-- Identify the occurrence within the point, without using an ownership
event to choose the callee, actuals or call kind. -/
def Points.callOccurrence (ps : Points) (pt : SourcePt) : Option (Nat × Nat × Nat) := do
  let (fn, _) ← ps.code.nodeOf ps.bodies pt
  let (part, js) ← ps.bodies.nodesOf pt
  js.findSome? fun j => do
    let node ← part.body.nodes[j]?
    let prior ← node.evs.findIdx? fun
      | .call .. | .update .. | .start .. => true
      | _ => false
    return (fn, j, prior)

def Points.callUse (ps : Points) (r : RecordBody) (o : Outer) (pt : SourcePt) :
    Option CallUse :=
  match ps.callOccurrence pt, ps.bodies.nodesOf pt, r.statement pt.pos, r.built.boundary? r.caller with
  | some (fn, j, prior), some (part, _), some (i, _), some self =>
    let b := r.built
    let I := chapterInput b o ps.code.base.params
    let inputs := ps.inputs b o I r part self fn
    let facts := inputs.facts j
    r.atUse I inputs.flow pt.pos i j prior facts.positions facts.captures (inputs.raw j)
  | _, _, _, _ => none

end Kernel.ReadProgram
