import Whitefoot.Judge
import Whitefoot.ReadProgram.Boundaries
import Whitefoot.ReadRecords.Values

/-!
# The arguments and paths of a call (FN-2, EFF-5)

The record names a call by its original span within its caller instance.
Supplied functions use the very application that links the rows, including
type arguments inferred at a window call. A construction, operation or
exchange has no call boundary.
-/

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

/-- What the chapter 6 bindings and the flow of references give at a point.
A reference binding gives its possible targets after dereferencing, including
their key-set dependencies. A whole constant read has no path. -/
structure PlaceScope where
  inv : Inventory
  binding : String → Option (Ty × BindMode × ActualPlaces)
  value : AtomW → Option String

/-- A parameter names either its own storage or the place its caller passed.
No selection the caller made is spelled in this function [REF-1]. -/
def Callable.parameter (c : Callable) (x : String) : Option (Ty × BindMode × ActualPlaces) := do
  let (t, m) ← (c.params.lookup x).bind ReadBodies.held
  let root := if m == .own then SRoot.binding x else .refParam x
  return (t, m, { paths := [⟨root, []⟩] })

/-- A whole integer constant became a literal in the expanded source, so
it contributes no access. Resolve it in the record where it was written. -/
def RecordBody.folded (r : RecordBody) (i : Nat) (x : String) : Option Ty := do
  let stmt ← r.scope.d.stmts[i]?
  let key ← match lookup r.scope (constNameUse x (some i) stmt.site) with
    | .ok (.target (.decl d _) _) => some (ConstId.named d)
    | .ok (.local l) => some (.parameter r.caller.inst l.name)
    | _ => none
  let c ← constantNamed r.built.constants (constantName key)
  guard c.int?.isSome
  return c.type

/-- Local references take their targets from the flow at this point.
An unknown target is not an empty set of accesses. -/
def RecordBody.places (r : RecordBody) (pos : SPos) (i : Nat)
    (targets : String → Option ActualPlaces) (value : AtomW → Option String) : PlaceScope :=
  let names := scopeAt r.fn pos
  { inv := r.built.inv, value
    binding := fun x => do
      match names.lookup x with
      | none => return (← r.folded i x, .own, { paths := [] })
      | some key =>
        if key == x then return ← r.caller.parameter x
        let (t, m) ← r.types.binding (← r.position x key) x
        if m == .own then return (t, m, { paths := [⟨.binding key, []⟩] })
        let actual ← targets key
        guard (!actual.paths.isEmpty)
        return (t, m, actual) }

/-- The written steps below a binding, with the values of their positions.
A page selector and its subscript name one step. Its count reads the length
word [OP-15]. -/
def PlaceScope.steps (sc : PlaceScope) : Ty → List Modules.PStep → Option (List RStep)
  | _, [] => some []
  | t, step :: rest => do
    let next (s : RStep) := do
      let u ← l3Step sc.inv t s
      return s :: (← sc.steps u rest)
    match step with
    | .referent => none
    | .payload v x => next (.payload v x)
    | .index i => next (.index (← sc.value i))
    | .range lo hi => next (.range (← sc.value lo) (← sc.value hi))
    | .field x =>
      if x == "pages" && hasPages sc.inv t then
        match rest with
        | [.field "len"] => return [.measure "len"]
        | .index a :: tail =>
          let s := RStep.page (← sc.value a)
          let u ← l3Step sc.inv t s
          return s :: (← sc.steps u tail)
        | _ => none
      else if (l3Step sc.inv t (.measure x)).isSome then next (.measure x)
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
    return { base with
      paths := base.paths.map fun p => { p with steps := p.steps ++ below }
      offsets := base.offsets ++ offsets }

def PlaceScope.offsets (sc : PlaceScope) : List Modules.PStep → Option (List CodePath)
  | [] => some []
  | s :: ss => do return (← sc.offsetStep s) ++ (← sc.offsets ss)

def PlaceScope.offsetStep (sc : PlaceScope) : Modules.PStep → Option (List CodePath)
  | .index a => sc.offsetReads a
  | .range lo hi => do return (← sc.offsetReads lo) ++ (← sc.offsetReads hi)
  | _ => some []

def PlaceScope.offsetReads (sc : PlaceScope) : AtomW → Option (List CodePath)
  | .lit .. => some []
  | .read p | .move p | .borrow p => do
    let q ← sc.read p
    return q.offsets ++ q.paths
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
    guard (!consumes || actual.paths.length == 1)
    return (.byValue consumes actual.paths.head? (actual.paths.drop 1 ++ actual.offsets) v, [])

/-- Arguments are already in parameter order [GRAM-8]. Each key-set read
keeps its argument's ordinal, including where two arguments use one set. -/
def callAt (tc : TypeCells Ty) (concrete : Bool) (target : String) (callee : Boundary Ty RelClause) (c : CallW)
    (read : PlaceW → Option ActualPlaces) (value : AtomW → Option String) : Option CallSite := do
  guard (c.args.length == callee.params.length)
  let args ← (callee.params.zip c.args).mapM fun (formal, _, a) => argumentAt tc concrete read value formal a
  return { callee := target, args := args.map (·.1)
           selectors := (Modules.indexed args).flatMap fun (i, _, sets) => sets.map (i, ·) }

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
  | .measure m => ((I.measureCell (.owned t) m).bind MeasureCell.part).map .measure
  | .part w => some (.part t w)
  | .page i => (capture i).map (.page t)
  | .range lo hi => do return .range t (← capture lo) (← capture hi)
  | .index i => do
    let k ← capture i
    if I.cells.keyed t then return .key k
    if I.cells.segmented t then return .segment t k
    return .index t k
  | .below .. => none

/-- A loop header supplies the type below its known prefix and remembers
whether a path it summarized crossed a measure. A missing capture or type
leaves the path unresolved. OWN-7 then grants no separation. -/
def resolvePath (I : ChapterInput) (rootTy : SRoot → Option Ty) (capture : String → Option Sym)
    (summary : Nat → String → Option (Ty × Bool)) (p : CodePath) : Option (Loc Ty) := do
  let ty ← rootTy p.root
  let start : Loc Ty := .path ⟨p.root, []⟩
  let (loc, _) ← p.steps.foldlM (init := (start, ty)) fun (loc, t) s => do
    match s with
    | .below head holder =>
      let .path anchor := loc | none
      let (u, measured) ← summary head holder
      return (.cover anchor (head, holder) [] measured, u)
    | _ =>
      let step ← locationStep I capture t s
      let u ← l3Step I.inv t s
      return (loc.extend [step], u)
  return loc

/-! ## Effects contributed by the statement itself [EFF-2] -/

private def readsOf (ps : List CodePath) : List PathAccess :=
  ps.map fun p => ⟨false, p⟩

/-- The types along the newly written part of a borrow. A ring subscript
reads the selected place even if the borrow goes on to select a field.
A page selection reads its base's length. A segment captures its length
only when the borrow ends there. -/
private def formation (inv : Inventory) (base : CodePath) (t : Ty) (steps : List RStep) :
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
    ty := (← l3Step inv ty step)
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
  let ty ← below.foldlM (l3Step sc.inv) t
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
  return !tc.copy (← steps.foldlM (l3Step sc.inv) t)

private def PlaceScope.access (sc : PlaceScope) (p : PlaceW) (write : Bool) : Option (List PathAccess) := do
  let places ← sc.read p
  return readsOf places.offsets ++ places.paths.map fun q => ⟨write, q⟩

/-- A boundary call contributes its row and by-value accesses separately
in `exhibited`. Its reference formations are evaluated in the caller.
Operations and constructors have no such boundary. -/
def RecordBody.contributions (r : RecordBody) (sc : PlaceScope) (i : Nat)
    (s : Modules.StmtW) : Option (List PathAccess) := do
  let tc := r.built.relationInput.cells
  let concrete := concreteInstance r.caller.inst
  let mut out ← match s.kind with
    | .assign p _ live => do
      if p.steps.isEmpty then
        let (_, mode, _) ← sc.binding p.base
        if !live || mode == .ref then return []
      sc.access p true
    | .letDestr _ _ _ _ p moved => do
      sc.access p (← if moved then sc.consumes tc concrete p else some false)
    | _ => some []
  for e in s.exprs do
    let kind ← match e with
      | .call c => r.callKind i c
      | _ => some .operation
    for a in e.atoms do
      match a with
      | .lit .. => pure ()
      | .borrow p => out := out ++ (← sc.borrowReads p)
      | .read p | .move p =>
        if kind == .operation then
          let (_, m, _) ← sc.binding p.base
          if m != .ref || !p.steps.isEmpty then
            let write ← if a.isMove then sc.consumes tc concrete p else some false
            out := out ++ (← sc.access p write)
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
