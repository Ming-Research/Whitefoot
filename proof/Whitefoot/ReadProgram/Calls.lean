module

public import Whitefoot.Judge
public import Whitefoot.Release
public import Whitefoot.StateAnswers
public import Whitefoot.ObligationProblem.Derives
public import Whitefoot.ReadProgram.LinkedSource
public import Whitefoot.ReadRecords.Values

/-!
# The arguments and paths of a call (FN-2, EFF-5)

The record names a call by its original span within its caller instance.
Supplied functions use the very application that links the rows, including
type arguments inferred at a window call. A construction, operation or
exchange has no call boundary.
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (Inst CallW PlaceW AtomW)

/-! ## Selection [GRAM-12, ERR-2] -/

/-- The label of a non-default arm. Resolve names in the original record,
then read the declaration from the same table that supplies the state.
The record splits a character literal before its suffix [FORM-5]. -/
def armLabel (b : Built) (sc : NameScope) (i : Nat) (a : Modules.ArmW) : Option Label := do
  match a.head with
  | .variant v .. => return .variant v
  | .lit text suffix =>
    if let some n := ReadRecords.bodyInt text.toList then return .int n
    let [.prim ty] := suffix | none
    let some (.char item _) := charShape (text ++ "_" ++ ty) | none
    return .int (Int.ofNat item.value)
  | .name x =>
    let use := { constNameUse x (some i) a.site with admits := [.namedConst] }
    let .ok (.target (.decl r _) _) := lookup sc use | none
    let entry ← constantNamed b.constants (constantName (.named r))
    return .int (← entry.int?)
  | .otherwise => none

/-- Each labeled arm selects one value. Only the last arm can be the
default. Keep repeated values for ERR-2 to judge. -/
def matchNode (b : Built) (sc : NameScope) (i : Nat) (t : Ty) (arms : List Modules.ArmW) :
    Option (NodeView Ty) := do
  let last ← arms.getLast?
  let other := last.head == .otherwise
  let labeled := if other then arms.dropLast else arms
  let labels ← labeled.mapM (armLabel b sc i)
  return .matchOn t (labels.map fun l => [l]) other

/-- The record of one body and the types of its expressions at this instance.
Positions are in the expanded body. Record indices are local to the original
declaration and do not number control-flow vertices. -/
structure RecordBody where
  built : Built
  caller : Callable
  fn : SourceFn
  scope : NameScope
  types : ReadBodies.BodyTypes Ty
  position : String → String → Option SPos

def recordBody (b : Built) (f : SourceFn) : Option RecordBody := do
  let caller ← b.callable? f.name
  let (m, file, d) ← Modules.definitionOf b.parts.raw caller.inst.fn
  let scope := NameScope.of b.parts.given.modules b.parts.given.types b.parts.raw m file d
  return ⟨b, caller, f, scope, ← b.types f.name, bindingPosition f⟩

/-- The evaluated statement of a value initializer has its own record.
An invariant is erased and has no statement in the record. -/
def RecordBody.statement (r : RecordBody) (pos : SPos) : Option (Nat × Modules.StmtW) := do
  let s ← stmtAt r.fn.body pos
  let site ← r.built.siteOf (ReadBodies.evaluatedNode s)
  (Modules.indexed r.scope.d.stmts).find? fun (_, st) => st.site == site

def writtenMode : Ty × BindMode → PassMode × Ty
  | (t, .own) => (.owned, t)
  | (t@(.run ..), .ref) => (.rangeRef, t)
  | (t, .ref) => (.ref, t)

/-- What remains after the expression calls of a statement. The record
selects the judgment. The expression nodes are keys for chapter 7's type
reading, including the pre-unwrapping type at a forwarding statement. -/
def RecordBody.finishNode (r : RecordBody) (pos : SPos) (s : Tree) (i : Nat) (stmt : Modules.StmtW) :
    Option (NodeView Ty) := do
  let typed := fun e => (r.types.expr pos e).map writtenMode
  match stmt.kind with
  | .ret es =>
    let keys := rowExprs s.stmt
    guard (keys.length == es.length)
    return .ret (← keys.mapM typed)
  | .letProp .. =>
    let [e] := rowExprs s.stmt | none
    let (mode, t) ← typed e
    return .propagate mode t
  | .matchS _ arms => matchNode r.built r.scope i (← matchedType r.types pos s) arms
  | _ => return .other

/-! ## Calls -/

def callTarget (b : Built) (o : Outer) (caller : Inst) (call : CallW) : Option String :=
  let fn := b.parts.name caller
  match o.calls.find? fun c => c.caller == fn && c.site == call.site with
  | some c => some (match c.called with
    | .inl (a, _) => a.id
    | .inr h => h.name)
  | none => do
    let i ← ReadRecords.calledInstance b.parts.given.modules b.parts.typed caller call.site
    let name := b.parts.name i
    guard (b.callable? name).isSome
    return name

/-- The paths a place selects, the reads of its offsets and the key sets
on which the selection depends [REF-1, PRE-1]. -/
structure ActualPlaces where
  paths : List CodePath
  offsets : List CodePath := []
  selectors : List CodePath := []
  /-- Only a bare read of this integer is replaced by a literal in the source. -/
  folds : Bool := false

def ActualPlaces.operandPaths (ps : ActualPlaces) (a : AtomW) : List CodePath :=
  match a with
  | .read _ => if ps.folds then [] else ps.paths
  | _ => ps.paths

/-- What the chapter 6 bindings and the flow of references give at a point.
A reference binding gives its possible targets after dereferencing, including
their key-set dependencies. Constant addresses use the expanded declaration name. -/
structure PlaceScope where
  inv : Inventory
  binding : String → Option (Ty × BindMode × ActualPlaces)
  value : AtomW → Option String
  mode : String → Option BindMode := fun x => (binding x).map (·.2.1)

/-- A parameter names either its own storage or the place its caller passed.
No selection the caller made is spelled in this function [REF-1]. -/
def Callable.parameter (c : Callable) (x : String) : Option (Ty × BindMode × ActualPlaces) := do
  let (t, m) ← (c.params.lookup x).bind ReadBodies.held
  let root := if m == .own then SRoot.binding x else .refParam x
  return (t, m, { paths := [⟨root, []⟩] })

/-- Resolve a constant in the record where it was written, before deciding
whether this occurrence denotes storage or a literal. -/
def RecordBody.constantEntry (r : RecordBody) (i : Nat) (x : String) : Option ConstEntry := do
  let stmt ← r.scope.d.stmts[i]?
  let key ← match lookup r.scope (constNameUse x (some i) stmt.site) with
    | .ok (.target (.decl d _) _) => some (ConstId.named d)
    | .ok (.local l) => some (.parameter r.caller.inst l.name)
    | _ => none
  constantNamed r.built.constants (constantName key)

/-- A whole integer read contributes a literal to the symbolic arguments. -/
def RecordBody.folded (r : RecordBody) (i : Nat) (x : String) : Option (Ty × Int) := do
  let c ← r.constantEntry i x
  return (c.type, ← c.int?)

/-- A parameter's type and mode come from the signature. Like a local,
a reference parameter takes its current target from the flow [REF-1].
An unknown target is not an empty set of accesses. -/
def RecordBody.places (r : RecordBody) (pos : SPos) (i : Nat)
    (targets : String → Option ActualPlaces) (value : AtomW → Option String) : PlaceScope :=
  let names := scopeAt r.fn pos
  let declared (x key : String) : Option (Ty × BindMode) := do
    if key == x then (r.caller.params.lookup x).bind ReadBodies.held
    else r.types.binding (← r.position x key) x
  { inv := r.built.inv, value
    mode := fun x => (names.lookup x).bind fun key => (declared x key).map Prod.snd
    binding := fun x => do
      match names.lookup x with
      | none =>
        let c ← r.constantEntry i x
        return (c.type, .own, { paths := [⟨.constant (constantName c.id), []⟩], folds := c.int?.isSome })
      | some key =>
        let (t, m) ← declared x key
        if m == .own then return (t, m, { paths := [⟨.binding key, []⟩] })
        let actual ← targets key
        guard (!actual.paths.isEmpty)
        return (t, m, actual) }

/-- A dynamic selection can yield a run, a map slot or an Entries
view. Use the same types as chapter 6 for the rest of the path. -/
def callStep (inv : Inventory) (t : Ty) (s : RStep) : Option Ty := do
  if let .index x := s then
    let cells := (rowOf inv t).subscript
    if cells.contains .segmentOffset then
      guard (elementType inv t).isSome
      return subscriptType inv false false t
    if cells.contains .key || cells.contains .entryOffset then
      let .named _ (_ :: _) _ _ := t | none
      return subscriptType inv false (x.startsWith "@keys:") t
  l3Step inv t s

/-- OP-4 admits a KeySet selection only at the end of a borrow.
For a dereferenced key set take its current paths, including any
dependencies of the holder. A byte-key reference selects one slot. -/
def PlaceScope.keySetOffset (sc : PlaceScope) (a : AtomW) : Option ActualPlaces := do
  let .read ⟨x, [.referent], _⟩ := a | none
  let (ty, .ref, actual) ← sc.binding x | none
  guard ((rowOf sc.inv ty).measures.contains .bytesBounded)
  return actual

/-- The written steps below a binding, with the values of their positions.
A page selector and its subscript name one step. Its count reads the length
word [OP-15]. -/
def PlaceScope.steps (sc : PlaceScope) : Ty → List Modules.PStep → Option (List RStep)
  | _, [] => some []
  | t, step :: rest => do
    let next (s : RStep) := do
      let u ← callStep sc.inv t s
      return s :: (← sc.steps u rest)
    match step with
    | .referent => none
    | .payload v x => next (.payload v x)
    | .index i =>
      let k ← sc.value i
      if (rowOf sc.inv t).parts == .entriesOwned && (sc.keySetOffset i).isSome then
        next (.index ("@keys:" ++ k))
      else next (.index k)
    | .range lo hi => next (.range (← sc.value lo) (← sc.value hi))
    | .field x =>
      if x == "pages" && hasPages sc.inv t then
        match rest with
        | [.field "len"] => return [.measure "len"]
        | .index a :: tail =>
          let s := RStep.page (← sc.value a)
          let u ← callStep sc.inv t s
          return s :: (← sc.steps u tail)
        | _ => none
      else if x == "all" && hasSegments sc.inv t && rest.isEmpty then
        return [.index "@all"]
      else if (callStep sc.inv t (.measure x)).isSome then next (.measure x)
      else next (.field x)

mutual
/-- Resolve a place of a record. Reading a reference argument by its name
and reborrowing its referent give the same paths. -/
def PlaceScope.read (sc : PlaceScope) : PlaceW → Option ActualPlaces
  | ⟨x, ss, _⟩ => do
    let (t, mode, base) ← sc.binding x
    let below ← match mode, ss with
      | .ref, .referent :: rest => sc.steps t rest
      | .ref, [] => some []
      | .ref, _ => none
      | .own, _ => sc.steps t ss
    let offsets ← sc.offsets ss
    let selectors ← match below.getLast?, ss.getLast? with
      | some (.index k), some (.index a) =>
        if k.startsWith "@keys:" then
          (sc.keySetOffset a).map fun keys => base.selectors ++ keys.paths ++ keys.selectors
        else some base.selectors
      | _, _ => some base.selectors
    return {
      paths := base.paths.map fun p => { p with steps := p.steps ++ below }
      offsets := base.offsets ++ offsets
      folds := base.folds && ss.isEmpty
      selectors }

def PlaceScope.offsets (sc : PlaceScope) : List Modules.PStep → Option (List CodePath)
  | [] => some []
  | s :: ss => do return (← sc.offsetStep s) ++ (← sc.offsets ss)

def PlaceScope.offsetStep (sc : PlaceScope) : Modules.PStep → Option (List CodePath)
  | .index a => sc.offsetReads a
  | .range lo hi => do return (← sc.offsetReads lo) ++ (← sc.offsetReads hi)
  | _ => some []

def PlaceScope.offsetReads (sc : PlaceScope) : AtomW → Option (List CodePath)
  | .lit .. => some []
  | a@(.read p) | a@(.move p) | a@(.borrow p) => do
    let q ← sc.read p
    return q.offsets ++ q.operandPaths a
end

/-- One argument at the point where its value has been captured. A copied
place can have several targets. All are reads, whereas a move consumes the
one place it names. A constant folded to a literal has no storage path. -/
def argumentAt (tc : TypeCells Ty) (concrete : Bool)
    (read : PlaceW → Option ActualPlaces) (value : AtomW → Option String)
    (formal : BoundaryParam Ty) (a : AtomW) : Option (CallArg × List CodePath) := do
  if formal.mode != .owned then
    let p ← match a with
      | .read p | .borrow p => read p
      | _ => none
    guard (!p.paths.isEmpty)
    return (.ref p.paths, p.selectors)
  let v ← value a
  match a with
  | .lit .. => return (.byValue false none [] v, [])
  | .borrow _ => none
  | .read p | .move p =>
    let actual ← read p
    -- Chapter 6 has matched the argument's type to the instantiated
    -- parameter. At a copy type a template's move denotes a read [FN-2].
    let consumes := a.isMove && !(concrete && tc.copy formal.type)
    let paths := actual.operandPaths a
    guard (!consumes || paths.length == 1)
    return (.byValue consumes paths.head? (paths.drop 1 ++ actual.offsets) v, [])

/-- Arguments are already in parameter order [GRAM-8]. Each key-set read
keeps its argument's ordinal, including where two arguments use one set. -/
def callAt (tc : TypeCells Ty) (concrete : Bool) (target : String) (callee : Boundary Ty RelClause) (c : CallW)
    (read : PlaceW → Option ActualPlaces) (value : AtomW → Option String) : Option CallSite := do
  guard (c.args.length == callee.params.length)
  let args ← (callee.params.zip c.args).mapM fun (formal, _, a) => argumentAt tc concrete read value formal a
  return { callee := target, args := args.map (·.1)
           selectors := (Modules.indexed args).flatMap fun (i, _, sets) => sets.map (i, ·)
           borrowOffsets := (Modules.indexed c.args).flatMap fun (i, _, a) =>
             match a with
             | .borrow p => ((read p).toList.flatMap (·.offsets)).map (i, ·)
             | _ => [] }

inductive CallKind where
  | boundary
  | exchange
  | operation
  deriving BEq

/-- Only the resolved prelude exchange has the accesses of OP-11. -/
def RecordBody.callKind (r : RecordBody) (i : Nat) (c : CallW) : Option CallKind := do
  match ← calleeOf r.scope (some i) c with
  | .construct .. | .op _ => return .operation
  | .prelude "swap" => return .exchange
  | _ => return .boundary

/-- Read every boundary call in evaluation order, including each expression
of a return. Only operations without a callable boundary are left out. -/
def RecordBody.callsAt (r : RecordBody) (o : Outer) (prog : Prog Ty RelClause) (sc : PlaceScope)
    (i : Nat) (stmt : Modules.StmtW) : Option (List (Modules.Site × CallSite)) := do
  let mut calls := []
  for c in stmt.calls do
    if (← r.callKind i c) == .boundary then
      let target ← callTarget r.built o r.caller.inst c
      let boundary ← boundaryOf prog target
      let site ← callAt r.built.relationInput.cells (concreteInstance r.caller.inst) target boundary c sc.read sc.value
      calls := calls ++ [(c.site, site)]
  return calls

/-! ## From the names in a substituted path to the locations of OWN-7 -/

/-- The ordinal or captured position of a step from a given type. -/
def locationStep (I : ChapterInput) (capture : String → Option Sym) (t : Ty) : RStep → Option (StepR Ty)
  | .field x => (I.field (.owned t) x).map fun f => .field f.1
  | .payload v x => do
    let k ← (I.variants (.owned t)).bind (indexIn v)
    let (i, _) ← I.payloadField (.owned t) v x
    return .payload k i
  | .measure m =>
    if t matches .run .. then
      if m == "len" then some (.measure Layout.len) else none
    else ((I.measureCell (.owned t) m).bind MeasureCell.part).map .measure
  | .part w => some (.part t w)
  | .page i => (capture i).map (.page t)
  | .range lo hi => do return .range t (← capture lo) (← capture hi)
  | .index i => do
    if i == "@all" then
      guard (I.cells.segmented t)
      return .segAll t
    if i.startsWith "@keys:" then
      guard (I.cells.keyed t)
      return .keys (← capture (i.drop 6).toString)
    let k ← capture i
    if I.cells.keyed t then return .key k
    if I.cells.segmented t then return .segment t k
    return .index t k
  | .below .. => none

/-- A loop header supplies the type below its known prefix and remembers
whether a path it summarized crossed a measure. A missing capture or type
leaves the path unresolved. OWN-7 then grants no separation. -/
def resolvePath (I : ChapterInput) (rootTy : SRoot → Option Ty) (capture : String → Option Sym)
    (summary : SRoot → Nat → String → Option (Ty × Bool)) (p : CodePath) : Option (Loc Ty) := do
  let ty ← rootTy p.root
  let start : Loc Ty := .path ⟨p.root, []⟩
  let (loc, _) ← p.steps.foldlM (init := (start, ty)) fun (loc, t) s => do
    match s with
    | .below head holder =>
      let .path anchor := loc | none
      let (u, measured) ← summary anchor.root head holder
      return (.cover anchor (head, holder) [] measured, u)
    | _ =>
      let step ← locationStep I capture t s
      let u ← callStep I.inv t s
      return (loc.extend [step], u)
  return loc

/-! ## Reference holders at an occurrence [REF-1, PRE-1] -/

/-- Analyze once per function. Keep the ownership verdict together with
the inputs, including any refusal and the loop convergence flag. -/
structure ReferenceFacts where
  cells : TypeCells Ty
  answers : Nat → Query Ty → Bool
  body : Body Ty
  analysis : Analysis Ty

def referenceFacts (tc : TypeCells Ty) (pr : Nat → Query Ty → Bool) (b : Body Ty) : ReferenceFacts :=
  letI : DecidableEq Ty := Ty.decEq
  ⟨tc, pr, b, analyzeBody tc pr b⟩

section
local instance : DecidableEq Ty := Ty.decEq

/-- The same event order as programEvsAll. A use after the last event
may read the output, but an out-of-range occurrence has no state. -/
def ReferenceFacts.atOccurrence (flow : ReferenceFacts) (j prior : Nat) : Option (AState Ty) := do
  guard flow.analysis.converged
  let st ← (flow.analysis.pass.ins[j]?).bind id
  let n ← flow.body.nodes[j]?
  guard (prior ≤ n.evs.length)
  let c : Ctx Ty :=
    { tc := flow.cells, pr := flow.answers, body := flow.body, node := j, counted := countedAt flow.body j }
  return (passEvents c st (n.evs.take prior)).1

end

/-- Names for captured positions are local to the resolution table.
The inverse checks the full symbol, including a header's root and path.
A summary names the type at the selected target, before its suffix. -/
structure TargetReading where
  input : ChapterInput
  rootTy : SRoot → Option Ty
  name : Sym → Option String
  capture : String → Option Sym
  summary : SRoot → Nat → String → Option (Ty × Bool)
  /-- A named prefix and the same prefix with occurrence-specific positions. -/
  prefixes : List (CodePath × CodePath) := []
  aliases : List (String × String) := []

namespace TargetReading

def resolve (env : TargetReading) : CodePath → Option (Loc Ty) :=
  fun p =>
    let actual := env.prefixes.findSome? fun (named, captured) =>
      if p.root == named.root && named.steps.isPrefixOf p.steps then
        some { captured with steps := captured.steps ++ p.steps.drop named.steps.length }
      else none
    resolvePath env.input env.rootTy env.capture env.summary (actual.getD p)

/-- Index full symbols, including the root and step tags of a header
capture. Positions of the boundary keep their parameter names. Fresh
positions are outside the source alphabet, including a later use of
the same binding at a new value. -/
def ofState (I : ChapterInput) (body : Body Ty) (st : AState Ty)
    (positions : List (String × Sym)) (extra : List Sym) : TargetReading :=
  let locs := st.holders.flatMap fun h =>
    h.targets ++ h.dependencies.flatMap fun d => [d.target, d.selector]
  let syms := (extra ++ locs.flatMap Loc.syms).eraseDups
  let names := positions ++ (Modules.indexed syms).map fun (j, k) => ("@pos" ++ toString j, k)
  let rootTy := fun r => match r with
    | .state x => (body.decl? x).map (·.1)
    | _ => body.placeTy I.cells ⟨r, []⟩
  { input := I, rootTy
    name := fun k => (names.find? (·.2 == k)).map (·.1)
    capture := fun x => names.lookup x
    summary := fun root head holder => do
      let measured ← locs.findSome? fun
        | .cover anchor id _ m =>
          if anchor.root == root && id == (head, holder) then some m else none
        | _ => none
      let t ← if holder.startsWith "$keys" then rootTy root else (body.decl? holder).map (·.1)
      return (t, measured) }

/-- A segment run and a key set have no written effect-row position.
Use an unspellable position so EFF-2 stops its static prefix there.
Their physical steps remain distinct from element subscripts. -/
def codeStep (env : TargetReading) (t : Ty) : StepR Ty → Option RStep
  | .deref => none
  | .field i => do
    let d ← env.input.inv.declOf t
    return .field (← d.fields[i]?).name
  | .payload k i => do
    let vs ← env.input.tagged (.owned t)
    let v ← vs[k]?
    return .payload v.name (← v.fields[i]?).name
  | .measure m => do
    if m == Layout.len && (t matches .run ..) then return .measure "len"
    let c ← (measuresOf env.input.inv t).find? (·.part == some m)
    return .measure c.name
  | .part _ w => some (.part w)
  | .page _ i => (env.name i).map .page
  | .index _ i | .segment _ i | .key i => (env.name i).map .index
  | .range _ lo hi => do return .range (← env.name lo) (← env.name hi)
  | .segAll _ => some (.index "@all")
  | .keys i => do return .index ("@keys:" ++ (← env.name i))

def codeSteps (env : TargetReading) (start : Ty) (ss : List (StepR Ty)) :
    Option (List RStep) := do
  let mut t := start
  let mut out := []
  for step in ss do
    let s ← env.codeStep t step
    out := s :: out
    t ← callStep env.input.inv t s
  return out.reverse

/-- Preserve the known prefix of a loop cover as well as any subsequent
projection. A position that fails to round-trip is unresolved. -/
def path (env : TargetReading) (l : Loc Ty) : Option CodePath := do
  let a := l.known
  let pre ← env.codeSteps (← env.rootTy a.root) a.steps
  let steps ← match l with
    | .path _ => some pre
    | .cover _ (head, holder) suffix _ => do
      let (t, _) ← env.summary a.root head holder
      pure (pre ++ [.below head holder] ++ (← env.codeSteps t suffix))
  let p := CodePath.mk a.root steps
  letI : DecidableEq Ty := Ty.decEq
  guard (env.resolve p == some l)
  return p

/-- Check the holder first: resolve on an absent holder would leave a
dereference in the path. Preserve every alternative and selector. -/
def targets (env : TargetReading) (st : AState Ty) (key : String) : Option ActualPlaces := do
  let h ← st.holders.find? (·.name == key)
  guard (!h.targets.isEmpty)
  let p : RPlace Ty := ⟨.binding key, [.deref]⟩
  let paths ← (Kernel.resolve st p).mapM env.path
  let selectors ← (dependenciesOf st p).mapM fun d => env.path d.selector
  return { paths, selectors }

/-- The parameter roots in a row are entry roots even at an occurrence
after a rebinding. Current selections have already been substituted in
the actuals. Only withRow adds separation between roots. -/
def overlap (env : TargetReading) (body : Body Ty) (raw : Query Ty → Bool) : OverlapAt Ty where
  tc := env.input.cells
  pr q := !q.isApart && raw q
  resolve := env.resolve
  opened := body.atomicBinders.filterMap fun x => (body.decl? x).map fun d => (x, d.1)

end TargetReading

/-- The symbolic answers at the ownership numbering, before using the row.
A missing symbolic state supplies no fact. -/
def stateAnswers (I : ChapterInput) (heads : Nat → Nat → Option String) (bodies : OwnProgram Ty)
    (states : Nat → Nat → Option (State I.chapterSetting)) : Nat → Nat → Query Ty → Bool :=
  prOfStates ObligationProblem.derives heads bodies states

/-- Resolve boundary covers without asking for any holder computed by
the analysis. The node's position parameters denote their entry values. -/
def boundaryFacts (b : Built) (I : ChapterInput) (self : Boundary Ty RelClause) (body : Body Ty)
    (positions : List (String × Sym)) (raw : Nat → Query Ty → Bool) : ReferenceFacts :=
  letI : DecidableEq Ty := Ty.decEq
  letI := b.typeSys
  let env := TargetReading.ofState I body {} positions []
  referenceFacts I.cells (fun j => ((env.overlap body (raw j)).withRow self).pr) body

def positionPrefixes (rename : String → String) (p : CodePath) : List (CodePath × CodePath) :=
  let named := p.steps.map fun
    | .index x => RStep.index (rename x)
    | .page x => RStep.page (rename x)
    | .range a b => RStep.range (rename a) (rename b)
    | s => s
  (Modules.indexed p.steps).filterMap fun (j, step) =>
    if step.isPosition then
      some (CodePath.mk p.root (named.take (j + 1)), CodePath.mk p.root (p.steps.take (j + 1)))
    else none

/-- Keep a separate inverse for each position-bearing prefix. For example
the two indices in dst[i] = src[i] have one static spelling but distinct
ownership symbols. Read the record with fresh names first, so even repeated
positions in a range or in successive steps retain their own identities. -/
def RecordBody.positionEnv (r : RecordBody) (I : ChapterInput) (body : Body Ty)
    (st : AState Ty) (pos : SPos) (i : Nat) (positions : List (String × Sym))
    (captures : List (Modules.Site × Sym)) : TargetReading := Id.run do
  let extra := captures.map (·.2)
  let env := TargetReading.ofState I body st positions extra
  if (positions.map Prod.fst).eraseDups.length == positions.length then return env
  let raw := TargetReading.ofState I body st [] extra
  let sc := r.places pos i (raw.targets st) fun a => (captures.lookup a.site).bind raw.name
  let some stmt := r.scope.d.stmts[i]? | return env
  let sources := (stmt.exprs.flatMap Modules.ExprW.atoms).filterMap fun
    | .read p | .move p | .borrow p => some p
    | .lit .. => none
  let places := match stmt.kind with
    | .assign p .. | .letDestr _ _ _ _ p _ => p :: sources
    | _ => sources
  let paths := (places.filterMap sc.read).flatMap fun a => a.paths ++ a.offsets ++ a.selectors
  let rename := fun x => ((raw.capture x).bind env.name).getD x
  let prefixes := paths.flatMap (positionPrefixes rename)
  -- If two different captures have the same named prefix, spell the
  -- later occurrence with its own symbol. Never choose between two
  -- different locations by the order of the arguments at the call.
  let ambiguous := prefixes.filter fun (p, q) =>
    prefixes.any fun (p', q') => p == p' && q != q'
  let aliases := (ambiguous.flatMap fun (_, q) => q.steps.flatMap RStep.names).eraseDups.filterMap fun x => do
    let k ← raw.capture x
    let y ← env.name k
    guard (x != y && env.capture y != some k)
    return (x, y)
  let spelling := fun x => if (aliases.lookup x).isSome then x else rename x
  let prefixes := paths.flatMap (positionPrefixes spelling)
  return { env with
    name := fun k => (raw.name k).map spelling <|> env.name k
    aliases
    prefixes := prefixes.mergeSort fun a b => a.1.steps.length >= b.1.steps.length }

/-- A record occurrence and its point in the converged analysis.
The captures are indexed by sites in the original declaration. -/
structure CallUse where
  state : AState Ty
  env : TargetReading
  places : PlaceScope
  node : OverlapAt Ty

def RecordBody.atUse (r : RecordBody) (I : ChapterInput) (flow : ReferenceFacts)
    (pos : SPos) (i j prior : Nat) (positions : List (String × Sym))
    (captures : List (Modules.Site × Sym)) (raw : Query Ty → Bool) : Option CallUse :=
  match flow.atOccurrence j prior with
  | none => none
  | some st =>
    let env := r.positionEnv I flow.body st pos i positions captures
    let value := fun (a : AtomW) => (captures.lookup a.site).bind env.name
    some ⟨st, env, r.places pos i (env.targets st) value, env.overlap flow.body raw⟩

/-! ## Effects contributed by the statement itself [EFF-2] -/

def readsOf (ps : List CodePath) : List PathAccess :=
  ps.map fun p => ⟨false, p⟩

/-- The types along the newly written part of a borrow. A ring subscript
reads the selected place even if the borrow goes on to select a field.
A page selection reads its base's length. A segment captures its length
only when the borrow ends there. -/
def formation (inv : Inventory) (base : CodePath) (t : Ty) (steps : List RStep) :
    Option (List CodePath) := do
  let mut ty := t
  let mut path := base
  let mut reads : List CodePath := []
  let mut ring := false
  let mut segment := false
  for step in steps do
    segment := false
    match step with
    | .index _ =>
      match ty with
      | .named (.prelude "Ring") .. => ring := true
      | .named (.prelude "Segments") .. => segment := true
      | _ => pure ()
    | .page _ => reads := reads ++ [{ path with steps := path.steps ++ [.measure "len"] }]
    | _ => pure ()
    ty := (← callStep inv ty step)
    path := { path with steps := path.steps ++ [step] }
  if ring then reads := reads ++ [path]
  if segment then reads := reads ++ [{ path with steps := path.steps ++ [.measure "len"] }]
  return reads

/-- Passing a held reference repeats no selection its formation made. -/
def PlaceScope.borrowReads (sc : PlaceScope) (p : PlaceW) : Option (List PathAccess) := do
  let (t, mode, base) ← sc.binding p.base
  let steps ← match mode, p.steps with
    | .ref, .referent :: ss => some ss
    | .ref, [] => some []
    | .ref, _ => none
    | .own, ss => some ss
  let all := steps.getLast? == some (.field "all")
  let below ← sc.steps t (if all then steps.dropLast else steps)
  let ty ← below.foldlM (callStep sc.inv) t
  let captureAll := all && (rowOf sc.inv ty).subscript.contains .segmentOffset
  let below ← if all && !captureAll then sc.steps t steps else some below
  let paths ← base.paths.mapM fun root => do
    let rs ← formation sc.inv root t below
    if captureAll then return rs ++ [{ root with steps := root.steps ++ below ++ [.measure "len"] }]
    return rs
  return readsOf ((← sc.offsets steps) ++ paths.flatten)

/-- At a generic instance OWN-16 can turn a written move into a copy. -/
def PlaceScope.consumes (sc : PlaceScope) (tc : TypeCells Ty) (concrete : Bool) (p : PlaceW) : Option Bool := do
  if !concrete then return true
  let (t, m, _) ← sc.binding p.base
  let steps ← sc.steps t (if m == .ref then p.steps.drop 1 else p.steps)
  return !tc.copy (← steps.foldlM (callStep sc.inv) t)

def PlaceScope.access (sc : PlaceScope) (p : PlaceW) (write : Bool) : Option (List PathAccess) := do
  let places ← sc.read p
  return readsOf places.offsets ++ places.paths.map fun q => ⟨write, q⟩

/-- A boundary call contributes its row and by-value accesses separately
in `exhibited`. Its reference formations are evaluated in the caller.
Operations and constructors have no such boundary. -/
def RecordBody.contributions (r : RecordBody) (sc : PlaceScope) (i : Nat)
    (s : Modules.StmtW) (destination := true) (operands := true) : Option (List PathAccess) := do
  let tc := r.built.relationInput.cells
  let concrete := concreteInstance r.caller.inst
  let mut out ← if !destination then some [] else match s.kind with
    | .assign p _ live => do
      -- Only the destination contribution is empty. Still read the RHS.
      if p.steps.isEmpty then
        if !live || (← sc.mode p.base) == .ref then pure [] else sc.access p true
      else sc.access p true
    | .letDestr _ _ _ _ p moved => do
      sc.access p (← if moved then sc.consumes tc concrete p else some false)
    | _ => some []
  if !operands then return out
  -- Form each borrow and read the selected handle in written order.
  -- StmtW.exprs lists these same borrows [SHARE-2].
  if let .atomicS handles _ := s.kind then
    for handle in handles do
      let formationReads ← sc.borrowReads handle.source
      let selected ← sc.read handle.source
      out := out ++ formationReads ++ readsOf selected.paths
    return out
  for e in s.exprs do
    let kind ← match e with
      | .call c => r.callKind i c
      | _ => some .operation
    for a in e.atoms do
      match a with
      | .lit .. => pure ()
      | .borrow p =>
        out := out ++ (← sc.borrowReads p)
        -- Dispatch reads the tag even when the scrutinee is borrowed.
        -- An ordinary borrow still contributes only formation reads.
        if s.kind matches .matchS (.atom (.borrow _)) _ then
          out := out ++ readsOf (← sc.read p).paths
      | .read p | .move p =>
        if kind == .operation then
          let (_, m, _) ← sc.binding p.base
          if m != .ref || !p.steps.isEmpty then
            let write ← if a.isMove then sc.consumes tc concrete p else some false
            let places ← sc.read p
            out := out ++ readsOf places.offsets ++ (places.operandPaths a).map fun q => ⟨write, q⟩
    if kind == .exchange then
      for a in e.atoms do
        let p ← match a with
          | .borrow p | .read p => some p
          | _ => none
        -- The borrow above already contributed the offset reads.
        let places ← sc.read p
        guard (!places.paths.isEmpty)
        out := out ++ places.paths.map fun q => ⟨true, q⟩
  return out

end Kernel.ReadProgram

namespace Kernel.ReadProgram

open Modules (StmtW indexed)

/-- References into the preorder statement list and its block scopes.
These are independent of the node numbers assigned to execution points. -/
inductive RecordTarget where
  | stmt (i : Nat)
  | block (scope : List Nat)
  | exit (scope : List Nat)
  | header (i : Nat)
  | update (i : Nat)
  | sink
  deriving BEq, DecidableEq, Repr

def normalTarget (ss : List StmtW) (i : Nat) (s : StmtW) : RecordTarget :=
  match (indexed ss).find? (fun (j, t) => i < j && t.scope == s.scope) with
  | some (j, _) => .stmt j
  | none => .exit s.scope

def insideChild (scope : List Nat) (s : StmtW) (k : Nat) : Bool :=
  scope.take (s.scope.length + 1) == s.scope ++ [k]

def loopOf (ss : List StmtW) (s : StmtW) (label : Option String) :
    Option (Nat × StmtW) :=
  (indexed ss).reverse.find? fun (_, t) =>
    match t.kind with
    | .loop l k | .forLoop l _ _ _ k =>
      (label.isNone || label == l) && insideChild s.scope t k
    | _ => false

def nextIteration (i : Nat) (s : StmtW) : Option RecordTarget :=
  match s.kind with
  | .loop _ k => some (.block (s.scope ++ [k]))
  | .forLoop .. => some (.update i)
  | _ => none

/-- Structural edges of a statement, including the counted preheader.
A break inside a nested initializer still contributes to its target loop. -/
def recordTargets (ss : List StmtW) (i : Nat) : Option (List RecordTarget) := do
  let s ← ss[i]?
  let next := normalTarget ss i s
  let child := fun k => RecordTarget.block (s.scope ++ [k])
  match s.kind with
  | .ret _ => return [.sink]
  | .letProp .. => return [next, .sink]
  | .letValue _ k => return [child k]
  | .give _ =>
    let (j, t) ← (indexed ss).reverse.find? fun (_, t) =>
      match t.kind with
      | .letValue _ k => insideChild s.scope t k
      | _ => false
    return [normalTarget ss j t]
  | .ifS _ a b =>
    let hasElse := ss.any fun t => t.scope == s.scope ++ [b]
    return [child a, if hasElse then child b else next]
  | .matchS _ arms => return arms.map fun a => child a.inner
  | .loop _ k =>
    let exits := ss.any fun t =>
      match t.kind with
      | .brk l => (loopOf ss t l).any fun p => p.1 == i
      | _ => false
    return if exits then [child k, next] else [child k]
  | .forLoop .. => return [.header i]
  | .brk l =>
    let (j, t) ← loopOf ss s l
    return [normalTarget ss j t]
  | .cont l =>
    let (j, t) ← loopOf ss s l
    return [← nextIteration j t]
  | .atomicS _ k =>
    -- The guard is a separate record in the inner scope. Its calls and
    -- accesses need their own reading before this edge can be used.
    if ss.any (fun t => t.scope == s.scope ++ [k] && match t.kind with
      | .guardS _ => true
      | _ => false) then none
    else return [child k]
  | .guardS _ => none
  | _ => return [next]

/-- Empty blocks keep their exit, including the self-edge of an empty
ordinary loop. Only the function's normal exit and return sink terminate. -/
def recordEdges (ss : List StmtW) : RecordTarget → Option (List RecordTarget)
  | .stmt i => recordTargets ss i
  | .sink | .exit [] => some []
  | .block scope =>
    match (indexed ss).find? (fun (_, t) => t.scope == scope) with
    | some (j, _) => some [.stmt j]
    | none => some [.exit scope]
  | .exit scope => do
    let (j, s) ← (indexed ss).find? fun (_, t) =>
      let owns := fun k => scope == t.scope ++ [k]
      match t.kind with
      | .loop _ k | .forLoop _ _ _ _ k | .letValue _ k | .atomicS _ k => owns k
      | .ifS _ a b => owns a || owns b
      | .matchS _ arms => arms.any fun a => owns a.inner
      | _ => false
    return [(nextIteration j s).getD (normalTarget ss j s)]
  | .header i => do
    let s ← ss[i]?
    let .forLoop _ _ _ _ k := s.kind | none
    return [.block (s.scope ++ [k]), normalTarget ss i s]
  | .update i => do
    let s ← ss[i]?
    let .forLoop .. := s.kind | none
    return [.header i]

end Kernel.ReadProgram

namespace Kernel.ReadProgram

local instance : DecidableEq Ty := Ty.decEq

/-- Use the state after argument evaluation, before the transfer's scope
exits. A truncated traversal is safe only if it already covers all roots
and is closed under owned parts. Otherwise the release remains unread. -/
def tailAt (tc : TypeCells Ty) (fuel : Nat) (body : Body Ty) (st : AState Ty)
    (soleReturn directSelf : Bool) : Option TailFacts := do
  let owners ← st.live.mapM fun x => do
    let (t, .own) ← body.decl? x | none
    return (x, t)
  let roots := owners.map Prod.snd
  let types := typeTraversal tc fuel roots []
  guard (roots.all types.contains)
  guard (types.all fun t => (ownedPartTypes tc t).all types.contains)
  let liveRefs := st.holders.filterMap fun h =>
    if h.invalid.isSome then none else
      let paths := h.targets ++ h.dependencies.map (·.selector)
      let names := paths.filterMap fun p =>
        match p.known.root with
        | .binding x => some x
        | _ => none
      some (h.name, names.eraseDups)
  return { soleReturn, directSelf, liveRefs
           liveOwned := owners.map fun (x, t) => (x, tc.drop t)
           nonemptyRelease := owners.filterMap fun (x, t) =>
             if releaseDoesWork tc types t then some x else none }

end Kernel.ReadProgram

namespace Kernel.ReadProgram

/-- Only the marker is absent from the record. A formal can resolve
to the same instance but never qualifies as a direct self call [FN-10]. -/
def RecordBody.transferShape (r : RecordBody) (i : Nat) (c : Modules.CallW) :
    Option (Bool × Bool × Bool) := do
  let stmt ← r.scope.d.stmts[i]?
  let tree ← declarationNode r.built.parts.trees r.scope.f r.scope.d
  let node ← tree.subtrees.find? fun n =>
    n.prod == "call" && ReadRecords.nodeSpan r.scope.f n == c.site
  let sole := match stmt.kind with
    | .ret [.call x] => x.site == c.site
    | _ => false
  let direct ← match ← calleeOf r.scope (some i) c with
    | .source .. => do
      let parts := r.built.parts
      let target ← ReadRecords.calledInstance parts.given.modules parts.typed r.caller.inst c.site
      pure (target == r.caller.inst)
    | _ => some false
  return (hasLeaf node.kids "musttail", sole, direct)

end Kernel.ReadProgram
