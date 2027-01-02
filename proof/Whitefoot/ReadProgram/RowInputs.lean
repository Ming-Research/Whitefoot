module

public import Whitefoot.Forward
public import Whitefoot.OpTable
public import Whitefoot.ReadBodies.Types
public import Whitefoot.ReadProgram.BoundaryInputs

/-!
# What the rows ask of a program's types and names (GRAM-13, TYPE-6, OP-4)

The rows read a place's step, a match's arm and a callee from the tree alone.
No two declarations of the source share an offset, so what each step and arm
selects is found once, by the types of the function that holds it, and kept by
the offset of its first token. What a step or an arm has no type for is absent,
which the row reports, and is listed as unread.

The releases an edge owes depend on the bodies of chapter 7, which read these
parameters, and are not among them.
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (Site)
open ReadRecords (Unread)
open ReadBodies (BodyTypes)

/-! ## Types at the source's trees -/

/-- Where a span of the source is written, as `originOf` gives it. -/
def Built.origin (b : Built) (start stop : Nat) : Option Site :=
  let (k, from_, to) := b.spread.back start stop
  (b.units[k]?).map fun (u, _) => ⟨u.site.file, from_, to⟩

/-- The types of a function's body, asked at the nodes of the source and
answered by the record it is written in, at its instance. -/
def Built.types (b : Built) (fn : String) : Option (BodyTypes Ty) :=
  (b.parts.instances.find? (b.parts.name · == fn)).bind fun i =>
    (Modules.definitionOf b.parts.raw i.fn).bind fun (_, f, d) =>
      (declarationNode b.parts.trees f d).bind fun n =>
        let body := (readFn n).body
        (BodyTypes.ofRecords b.parts.given.modules b.parts.given.types b.parts.raw b.relationInput i body).map
          (·.through f body b.origin)

/-! ## Steps and arms -/

/-- What the rows ask of one step of a place. -/
structure StepRead where
  step : Option Nat := none
  subscript : Option Subscript := none
  measure : Option MeasureRead := none

/-- Whether a step is the page selector of a type [TYPE-10]: a field of the
word comes before it. -/
def selectsPages (tc : TypeCells Ty) (bt : BodyTypes Ty) (t : Ty) (s : Tree) : Bool :=
  match s.kids with
  | [.leaf _, .leaf x] => x.text == "pages" && tc.pageSize t != 0 && (bt.field t x.text).isNone
  | _ => false

/-- A step from a base of the type `t`. A run of elements has no cell of its
own: its offsets are those of the reference that names it [REF-4]. -/
def stepRead (tc : TypeCells Ty) (bt : BodyTypes Ty) (t : Ty) (s : Tree) : StepRead :=
  match s.kids with
  | [.leaf _, .leaf x] => { step := bt.field t x.text, measure := bt.measure t x.text }
  | [.leaf _, .leaf v, .leaf _, .leaf x] => { step := (bt.payload t v.text x.text).map (·.2) }
  | .leaf _ :: .node .. :: _ =>
    match t with
    | .run .. => {}
    | _ =>
      -- A segment reads the boundary table through the base storage
      -- cells. No individual slot is addressed by its segment number.
      if tc.segmented t && !hasNode s.kids "range_tail" then {}
      else { subscript := if (tc.elem t).isSome || tc.segmented t then some (tc.subscript t) else none }
  | _ => {}

/-- The steps of a place, each with what it selects, and none where the place
before it has no type. The step after the page selector takes the cell of the
paged type; the page count is no word the rows read. -/
def placeReads (tc : TypeCells Ty) (bt : BodyTypes Ty) (pos : SPos) (p : Tree) : List (Tree × Option StepRead) :=
  let steps := p.kids.drop 1
  let base (n : Nat) : Option Ty := (bt.place pos p n).map (·.1)
  (Modules.indexed steps).map fun (n, s) =>
    let after := if n == 0 then none else
      (base (n - 1)).filter fun t => (steps[n - 1]?).any (selectsPages tc bt t)
    match after with
    | some t => (s, some (match s.kids with
        | [.leaf _, .leaf _] => {}
        | _ => stepRead tc bt t s))
    | none => (s, (base n).map (stepRead tc bt · s))

/-- The type a statement's `match` dispatches on [GRAM-12, OWN-13]. -/
def matchedType (bt : BodyTypes Ty) (pos : SPos) (s : Tree) : Option Ty :=
  ((ReadBodies.evaluatedNode s).kids.find? (·.prod == "expr")).bind fun e =>
    match scrutineeThrough? e with
    | some p => (bt.place pos p (p.kids.length - 1)).map (·.1)
    | none => (bt.expr pos e).map (·.1)

/-- The arms of a statement that name a variant, each with its tag and its
fields. -/
def armReads (bt : BodyTypes Ty) (pos : SPos) (s : Tree) : List (Tree × Option (Nat × List String)) :=
  (armsOf s).filterMap fun a =>
    match firstLeaf? a.kids with
    | some t => if t.shape == .upper then some (a, (matchedType bt pos s).bind (bt.variant · t.text)) else none
    | none => none

/-- The offset a node starts at. -/
def startOf (n : Tree) : Option Nat := n.tokens.head?.map (·.start)

/-- The steps and the arms of the program, by their offsets. -/
structure Selected where
  storage : List (Nat × Ty) := []
  steps : List (Nat × StepRead) := []
  arms : List (Nat × Nat × List String) := []
  unread : List Unread := []

def Selected.storageType (sel : Selected) (p : Tree) : Option Ty :=
  p.tokens.getLast?.bind fun t => sel.storage.lookup t.start

def selectedOf (b : Built) : Selected :=
  let tc := b.relationInput.cells
  let found := b.source.fns.flatMap fun f =>
    let bt := b.types f.name
    (fnPositions f).flatMap fun pos => (stmtAt f.body pos).toList.flatMap fun s =>
      -- a clause's place is erased, and no row takes its steps
      let places := (ownNodes true ((s.tokens.length + 1) * 128) s).filter (·.prod == "place")
      let steps := places.flatMap fun p =>
        match bt with
        | some bt => placeReads tc bt pos p
        | none => (p.kids.drop 1).map (·, none)
      let arms := match bt with
        | some bt => armReads bt pos s
        | none => []
      steps.map Sum.inl ++ arms.map Sum.inr
  let missing (n : Tree) : List Unread :=
    ((startOf n).bind fun start => (n.tokens.getLast?.bind fun t => b.origin start t.stop)).toList.map fun site =>
      { site, form := .untypedExpression }
  -- Index a place prefix by its last token, which survives replacement
  -- of an earlier offset by a held operand.
  let storage := b.source.fns.flatMap fun f =>
    (b.types f.name).toList.flatMap fun bt =>
      (fnPositions f).flatMap fun pos => (stmtAt f.body pos).toList.flatMap fun s =>
        let places := (ownNodes true ((s.tokens.length + 1) * 128) s).filter (·.prod == "place")
        places.flatMap fun p => (Modules.indexed p.kids).filterMap fun (n,part) => do
          let t ← (bt.place pos p n).map Prod.fst
          let tok ← part.tokens.getLast?
          return (tok.start, t)
  { storage
    steps := found.filterMap fun
      | .inl (n, some r) => (startOf n).map (·, r)
      | _ => none
    arms := found.filterMap fun
      | .inr (n, some r) => (startOf n).map (·, r)
      | _ => none
    unread := found.flatMap fun
      | .inl (n, none) | .inr (n, none) => missing n
      | _ => [] }

/-! ## Callees -/

/-- What a callee's words name in the source: a function of it; the exchange; a
function with no source body, by its written name; a row of the operation
table; a construction, with its tag and its fields in declared order. A
prelude variant is written alone, and a source enum's after the enum. -/
def calleeAt (hosts : List String) (src : Source) : List String → Callee
  | [n] =>
    if (src.fn? n).isSome then .function n
    else if n == "swap" then .exchange
    else if hosts.contains n || (Prelude.function? n).isSome then .external n
    else match OpFamily.ofSpelling? n, Prelude.constructor? n, src.structs.lookup n, Prelude.nominals.lookup n with
      | some (.op _), _, _, _ => .operation n
      | _, some c, _, _ => .construction c.tag (c.variant.fields.map (·.name))
      | _, _, some fields, _ => .construction 0 fields
      | _, _, _, some d => if d.fields.isEmpty then .unresolved ("the name " ++ n ++ " is not in scope")
          else .construction 0 (d.fields.map (·.name))
      | _, _, _, _ => .unresolved ("the name " ++ n ++ " is not in scope")
  | [e, v] =>
    match (src.enums.lookup e).bind fun vs => (vs.findIdx? (·.1 == v)).bind fun k => (vs[k]?).map (k, ·.2) with
    | some (k, fields) => .construction k fields
    | none => .unresolved ("the name " ++ (e ++ "::" ++ v) ++ " is not in scope")
  | path => .unresolved ("the name " ++ "::".intercalate path ++ " is not in scope")

/-! ## The parameters -/

/-- The result types of a function of the source, where each is owned. -/
def Built.resultTypes (b : Built) (fn : String) : Option (List Ty) :=
  (b.callable? fn).bind fun c => c.results.mapM fun x => MT.ownedTy? x.2

/-- The functions with no source body that a call names as their instances: the
host functions, and those of the prelude that a call through a formal runs. -/
def calleeHosts (b : Built) (o : Outer) : List String :=
  (b.callables.filter (!·.bodied)).map (·.name) ++ o.apps.map (·.1.id)

/-- What a caller of a function formal sees of its declaration. -/
def Callable.formalDecl (c : Callable) : FormalDecl where
  name := c.name
  params := c.params.map (·.1)
  waits := c.waits
  repeatable := c.repeatable
  references := (c.params.filter (·.2.isRef)).map (·.1)
  row := c.row.filterMap fun e => (c.params.findIdx? (·.1 == e.entry.root)).map (e.entry.cat == .writes, ·, e.region)

/-- A type as the source writes it. -/
def Built.writtenType (b : Built) (t : Ty) : String :=
  ((typeWords b.parts.name t).map fun ws => String.join (ws.map (·.2))).getD t.text

/-- What the formal that a call goes through declares, by the function that
writes the call and the offset of its callee. -/
def formalDecls (b : Built) (o : Outer) (caller : String) (offset : Nat) : Option FormalDecl :=
  (o.formals.find? fun c => c.caller == caller && c.offset == offset).bind fun c =>
    (b.callable? c.formal).map fun d =>
      { d.formalDecl with typeArgs := ((o.app? c.target).map fun x => x.1.types.map b.writtenType).getD [] }

/-- The handle at the written ordinal. For an unprojected binding the
declaration suffices even when the record has no expression for its use. -/
def Built.handleAt (b : Built) (fn : String) (pos : SPos) (k : Nat) : Option Ty := do
  let f ← b.source.fn? fn
  let stmt ← stmtAt f.body pos
  let (_, tree) ← (atomicTargets stmt.stmt)[k]?
  let bt ← b.types fn
  if let some (t, _) := bt.place pos tree (tree.kids.length - 1) then return t
  let [tok] := tree.tokens | none
  let key := ((scopeAt f pos).lookup tok.text).getD tok.text
  let at_ ← bindingPosition f tok.text key
  return (← bt.binding at_ tok.text).1

def Built.onceAt (b : Built) (fn : String) (pos : SPos) (k : Nat) : Option Bool := do
  let handle ← b.handleAt fn pos k
  let state ← b.relationInput.cells.state handle
  settlesOnce b.inv state

/-- Module identity for the authority check of a settling state. Host
identities use the program's own standard library root. -/
def Built.atomicModules (b : Built) (fn : String) (pos : SPos) (i : Nat) :
    Option (Modules.ModId × Modules.ModId) := do
  let caller ← b.callable? fn
  let .decl writer _ := caller.inst.fn | none
  let handle ← b.handleAt fn pos i
  let .named id .. ← b.relationInput.cells.state handle | none
  let .decl owner _ := id.toRef b.parts.raw.stdRoot | none
  return (writer, owner)


/-- The rows' parameters that no body decides. -/
def rowInputs (b : Built) (o : Outer) (sel : Selected) : RowParams :=
  let tc := b.relationInput.cells
  let hosts := calleeHosts b o
  let at_ (s : Tree) : Option StepRead := (startOf s).bind (sel.steps.lookup ·)
  Prelude.linkedParams
    { boundaries := BoundaryGraph.read b o
      formal := formalDecls b o
      concrete := fun fn => (b.callable? fn).any (fun c => concreteInstance c.inst)
      operation := tableOperation
      callee := calleeAt hosts
      release := fun _ _ _ => []
      readOnlyTarget := fun _ pt k => (b.handleAt pt.fn pt.pos k).map tc.readOnly
      settles := fun _ pt k => b.onceAt pt.fn pt.pos k
      resultRelease := fun _ f => (b.resultTypes f.name).map (resultListWalk tc)
      copyResult := fun f k => ((b.resultTypes f.name).bind (·[k]?)).map tc.copy
      discarded := fun _ f => (b.resultTypes f.name).map (·.map (releaseWalk tc))
      step := fun _ s => (at_ s).bind (·.step)
      arm := fun _ a => (startOf a).bind (sel.arms.lookup ·)
      storage := fun _ p => (sel.storageType p).map tc.selectorCells
      subscript := fun _ s => (at_ s).bind (·.subscript)
      measure := fun _ s => (at_ s).bind (·.measure)
      outcome := fun _ => forwardOutcome Prelude.okTag Prelude.errTag
      constant := fun _ x => (constantNamed b.constants x).map (·.value) }
    tc (o.apps.map (·.1)) (o.apps.map (·.2.fn)) (o.names b)

end Kernel.ReadProgram
