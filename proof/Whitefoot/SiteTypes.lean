module

public import Whitefoot.SecondCaseState
public import Whitefoot.TypeArguments
public import Whitefoot.ReadRecords.Items
public import Whitefoot.DeclaredInvariants

/-!
# Declarations at sites of a single source

The site reader receives the declaration nodes of one bundle record. Put
each back in its item for the record reader. Keep that tree beside the view:
the view supplies typed signatures and identities, the tree the invariant
bodies. Visibility outside this module is immaterial to this reading.
-/

@[expose] public section


namespace Kernel

structure SiteSignature where
  scope : NameScope
  params : List (String × MT)
  results : List (String × MT)
  supplied : Bool

structure SiteTypes where
  inv : Inventory
  table : Option InvariantTable
  signatures : List (String × SiteSignature)

namespace SiteTypes

def file : Modules.FileId := ([], "source.wf")

-- Only declaration lookup and elaboration are asked of this bundle. Neither
-- uses the module heap walk or the inventory of operation spellings.
def modules : Modules.Params where
  ownStorageOnHeap _ := false
  partStep _ := []

def typing : L3Params := { opNames := [] }

/-- A bundle by itself lacks the std graph. Use the ordinary elaborator
for each readable subtree. When a host name needs the inventory, rebuild
its enclosing constructors from the same TYPE-6 lookup and FN-2 arguments. -/
def linkedType (inv : Inventory) (src : Source) (sc : NameScope) :
    Nat → Modules.TyW → Option Ty
  | 0, _ => none
  | fuel + 1, w => do
    if let some t := declaredTy sc w then return t
    match w with
    | .run :: rest => return .run false (← linkedType inv src sc fuel rest)
    | .name q k :: rest =>
      if k == 0 then
        guard rest.isEmpty
        let path ← match q.root with
          | .std => some ("std" :: q.comps)
          | .here => some (src.expand q.comps)
          | _ => none
        let name := "::".intercalate path
        guard (inv.find? (.host name)).isSome
        return .named (.host name) [] [] []
      let (items, []) ← takeItems rest.length k rest | none
      let found ← (lookup sc (typeNameUse q none default)).toOption
      let args ← items.mapM fun item => do
        match item with
        | [.const c] => return TArg.c (← (elabConst sc none default c).toOption)
        | _ => return TArg.ty (← linkedType inv src sc fuel item)
      return namedTy found args sc
    | _ => none

def read (src : Source) : SiteTypes :=
  if src.structs.isEmpty && src.enums.isEmpty && src.linked.isEmpty then
    { inv := Inventory.of [], table := some [], signatures := [] }
  else
    let items := src.decls.map fun d => Tree.node "item" [d]
    let read := items.map (ReadRecords.readItem file)
    let record : Modules.RecordView := { items := read.map (·.1), uses := read.flatMap (·.2) }
    let p : Modules.Program :=
      { host := {}, stdRoot := ["std"], graphs := [],
        main := .bundle [file], records := [(file, record)] }
    let inv := Inventory.ofProgram modules typing p
    let trees := fun f => if f == file then some (Tree.node "program" items) else none
    let table := if p.nominals.length == src.structs.length + src.enums.length &&
        p.nominals.all (fun (m, f, d) =>
          let sc := NameScope.of modules typing p m f d
          d.fields.all fun fld => (declaredTy sc fld.ty).isSome) then
        InvariantTable.ofProgram modules typing p trees
      else none
    let signatures := record.items.filterMap fun
      | .decl d =>
        if d.kind != .func then none else
          let sc := NameScope.of modules typing p bundleModule file d
          let mode := fun (x : Modules.Param) =>
            let t := paramMT sc x
            let resolved := if t.reads || src.linked.isEmpty then t else
              ((linkedType inv src sc x.ty.length x.ty).map fun u =>
                if x.kind == "&" then MT.ref (RefKind.ofReferent u) else .owned u).getD t
            (x.name, resolved)
          let sig : SiteSignature :=
            { scope := sc, params := d.header.params.map mode, results := d.header.results.map mode, supplied := !d.body }
          some (d.name, sig)
      | _ => none
    { inv, table, signatures }

/-- Only the type cells, fields, slots and value judgment are taken from
this input. Row effects and carried clauses are supplied by the site. -/
def cellsOf (d : SiteTypes) : ChapterInput where
  symbolicLayout _ := (1, 1)
  inv := d.inv
  order := {}
  consts := secondCaseRelSetting.constant
  rowPaths := secondCaseStateSetting.rowPaths
  rowWrites := secondCaseStateSetting.rowWrites
  rowOp := secondCaseStateSetting.rowOp
  constructed _ _ := none
  rowRefs := secondCaseStateSetting.rowRefs
  component := secondCaseStateSetting.component
  Carried := Lifted MT
  carries _ := []
  carriedClause := Lifted.clause
  accessible _ _ := true
  partDepth := 0

def params (d : SiteTypes) (src : Source) (fn : String) : List (String × MT) :=
  let old := (secondCaseParamTys src fn).map fun (x, t, _) => (x, t)
  match d.signatures.lookup fn with
  | none => old
  | some sig => sig.params.filterMap fun (x, t) =>
    if t.reads then some (x, t) else (old.lookup x).map (x, ·)

def result (d : SiteTypes) (src : Source) (fn : String) : Option (String × MT) :=
  match (d.signatures.lookup fn).bind (·.results.head?) with
  | some (x, .owned t) => some (x, .owned t)
  | _ => (secondCaseResult src fn).map fun (x, t) => (x, .owned t)

/-- Share the source's fields with the state, the proof terms and the
positions in the member's view. -/
def base (d : SiteTypes) : RelSetting :=
  let I := d.cellsOf
  { secondCaseRelSetting with
    field := I.field
    payloadField := fun t v f => match t, v, f with
      | .owned (.named (.prelude "Result") [a, _] [] []), "Ok", "value" => some (0, .owned a)
      | .owned (.named (.prelude "Result") [_, e] [] []), "Err", "error" => some (0, .owned e)
      | _, _, _ => I.payloadField t v f
    variants := fun t => match t with
      | .owned (.named (.prelude "Result") [_, _] [] []) => some ["Ok", "Err"]
      | _ => I.variants t
    referent := I.relSetting.referent
    element := I.element
    slot := I.slot
    hasMeasure := I.relSetting.hasMeasure
    measure := I.relSetting.measure
    isEquality := I.relSetting.isEquality
    rowType := I.relSetting.rowType }

def declared (d : SiteTypes) (t : MT) : List TypeInvariant :=
  match t, d.table with
  | .owned u, some tbl => (tbl.at u).map (·.measures d.base t)
  | _, _ => []

/-- A comparison can lose its integer operands at a concrete substitution
[REL-3]. Check the same use at the symbolic instance before classing it as
inactive. A bad declaration is not an inactive instance. -/
def inactive (d : SiteTypes) (t : MT) (i : TypeInvariant) : Bool :=
  match t with
  | .owned (.named id (_ :: _) cs fs) =>
    let fails := fun (σ : RelSetting) (u : σ.Ty) (items : List TypeInvariant) (item : TypeInvariant) =>
      (typeInvariantFailure σ { binder := some (item.binder, u)
                                consts := item.stated.names.filter fun x => (σ.constant x).isSome } items item).isSome
    if !fails d.base t (d.declared t) i then false else
      let symbolic := { d.base with isInteger := fun
        | .owned (.param _) => true
        | u => d.base.isInteger u }
      let n := ((d.inv.find? id).map (·.tparams.length)).getD 0
      let u := MT.owned (.named id ((List.range n).map Ty.param) cs fs)
      let items := d.declared u
      items.any fun j => j.name == i.name && !fails symbolic u items j
  | _ => false

/-- As in L3's release search, FN-6 supplies finiteness for applied types
of a regular inventory. Expand a shared descendant only once. -/
def collect (next : Ty → List Ty) (seen pending : List Ty) : Option (List Ty) :=
  match pending.dropWhile seen.contains with
  | [] => some seen
  | t :: rest => collect next (t :: seen) (next t ++ rest)
partial_fixpoint

def parts (d : SiteTypes) (t : Ty) : List Ty :=
  (collect (fun u => (stepsOf d.inv u).map PartStep.ty) [] [t]).getD []

def inputs (d : SiteTypes) (tbl : InvariantTable) (ts : List Ty) : CarryInputs d.base :=
  let present := fun (t : MT) (w : Owned) =>
    ((List.range ((lengthOf? t w).getD 0)).filter fun i =>
      (w.at? (d.base.slotPath t i)).isSome).map Int.ofNat
  let inp := CarryInputs.ofDeclared d.base (fun t => t.ownedTy?.getD .unit) MT.owned d.inv tbl
    (ts.map MT.owned) present
  { inp with declares := fun t => (inp.declares t).filter fun i => !d.inactive t i }

/-- Check the finite instance set before using the pruned enumeration.
The test is over the very steps the graph uses, including run elements. -/
def covers (d : SiteTypes) (inp : CarryInputs d.base) (root : MT) : Bool :=
  let found := fun (t : MT) => inp.instances.any fun v => v.same t
  found root && inp.instances.all fun u => (inp.steps u).all fun s => found s.ty

/-- A missing graph is an unread input. A refusal retains the excess witness.
Only the admitted branch asks the graph for its list. -/
def checked (d : SiteTypes) (inp : CarryInputs d.base) (root : MT) :
    Option (Except (CarryLimit.Refusal MT) (List (Lifted MT))) :=
  if d.covers inp root then
    let g := CarryLimit.carryGraph inp root
    match (CarryLimit.carryLimitC g).val with
    | some r => some (.error r)
    | none => some (.ok (CarryLimit.carriedC g).val)
  else none

def carried? (d : SiteTypes) (t : MT) :
    Option (Except (CarryLimit.Refusal MT) (List (Lifted MT))) := do
  let tbl ← d.table
  if tbl.all (·.2.invariants.isEmpty) then return .ok []
  let some u := t.ownedTy? | return .ok []
  d.checked (d.inputs tbl (d.parts u)) t

/-- The parameter itself and a reference's referent occupy distinct
positions in REL-3. Only the latter carries its owned parts. -/
def carries (d : SiteTypes) (t : MT) : List (Lifted MT) :=
  ((d.carried? t).bind Except.toOption).getD []

/-- One lazy reading for each distinct owned instance used by the
source signatures. Other roots use the same direct procedure. -/
def byInstance (d : SiteTypes) : MT → List (Lifted MT) :=
  let roots := d.signatures.flatMap fun (_, sig) =>
    (sig.params ++ sig.results).filterMap fun (_, t) => t.referent?
  let table := roots.eraseDups.map fun u => (MT.owned u, Thunk.mk fun _ => d.carries (.owned u))
  fun t => match table.find? (fun pair => pair.1.same t) with
    | some (_, items) => items.get
    | none => d.carries t

/-- Reject an incomplete declaration context before passing its carries
to a total reader. This checks the same owned roots and referents as REL-3. -/
def ready (d : SiteTypes) (fn : String) : Bool :=
  d.table.isSome && (d.signatures.lookup fn).all fun sig =>
    (sig.params ++ sig.results).all fun (_, t) =>
      t.referent?.any fun u => (d.carried? (.owned u)).any (·.toOption.isSome)

/-- A shared handle ends the walk, even if its state has fields. -/
def freeOf (d : SiteTypes) (cell : SharedCell) (t : Ty) : Bool :=
  (collect (ownedStepTys d.inv) [] [t]).any fun ts =>
    ts.all fun u =>
      match u with
      | .param _ => false
      | .named id .. => (d.inv.find? id).isSome && (rowOf d.inv u).shared != cell
      | _ => true

/-- For the shared-handle judgment follow exactly the steps in
TypeReaches, checking the closure against the same source cells. -/
def below (tc : TypeCells Ty) (t : Ty) : List Ty :=
  if tc.handle t then [] else tc.fields t ++ (tc.variants t).flatten ++ (tc.elem t).toList

def sharedFree (d : SiteTypes) (t : Ty) : Bool :=
  let tc := d.cellsOf.cells
  (collect (below tc) [] [t]).any fun ts =>
    let has := fun u => ts.any fun v => (MT.owned v).same (.owned u)
    has t && ts.all fun u =>
      let known := match u with
        | .param _ => false
        | .named id .. => (d.inv.find? id).isSome
        | _ => true
      known && (tc.state u).isNone && (below tc u).all has

/-- Elaborate the written type arguments in the caller's scope. The
prelude checks the bounds in the same inventory that supplies the state
fields, including for further handles and read-only views [SHARE-1]. -/
def objectTy (d : SiteTypes) (prm : RowParams) (src : Source) (fn : String)
    (env : List (String × MT)) (e : Tree) : Option MT := do
  let some sig := d.signatures.lookup fn | firstCaseExprTyIn prm src env e
  let [call] := e.kids | none
  let [name] := src.expand (callPath call) | none
  let args := ReadRecords.readTargs { file := file } (call.kids.find? (·.prod == "targs"))
  let ts ← args.1.mapM fun a => declaredTy sig.scope (ReadRecords.spelledToks a)
  let op ← Prelude.instanceOf name ts [] d.inv (boundsOf sig.scope sig.scope.d)
  let [result] := op.boundary.results | none
  return .owned result

def expr (d : SiteTypes) (prm : RowParams) (src : Source) (caller : String)
    (env : List (String × MT)) (e : Tree) : Option MT :=
  let ordinary := fun _ : Unit => exprTyWith prm src d.base.field (d.objectTy prm src caller) (fun g => (d.result src g).map Prod.snd) env e
  match instanceOf? prm src caller none e with
  | some (t, _) => do
    let decl ← src.linked.lookup t.name
    let [result] := decl.results | none
    return .owned result
  | none =>
    match e.kids with
    | [a, .node "infix_tail" [op, b]] =>
      let spelling := String.join (op.tokens.map (·.text))
      match OpFamily.ofSpelling? spelling with
      | some (.op o) =>
        if !o.isChecked then ordinary () else do
          let args ← [a, b].mapM fun x => (atomTyWith d.base.field env x).bind MT.ownedTy?
          return .owned (← opRowType d.inv [] spelling [] args)
      | _ => ordinary ()
    | _ => ordinary ()

/-- Read a handle through the same type cells as the state-opening edge. -/
def stateOf (d : SiteTypes) (t : MT) : Option MT :=
  t.ownedTy?.bind fun u => (d.cellsOf.cells.state u).map MT.owned

/-- A block binding is in scope at its own block only. Its type is needed
before reading any delivery from the block. -/
def inside (d : SiteTypes) (prm : RowParams) (src : Source) (fn : String) (env : List (String × MT))
    (p : SPos) (s : Tree) : List (String × MT) :=
  if s.prod == "atomic_stmt" then
    (atomicTargets s).filterMap fun (x, target) => do
      let h ← placeTyWith d.base.field env target
      let t ← firstCaseRefOf (← d.stateOf h)
      return (binderName x (p ++ [0]), t)
  else
    let m := (valueForm? s).getD s
    if m.prod != "match_stmt" && m.prod != "value_match" then [] else
    let scrutinee := m.kids.find? (·.prod == "expr")
    (armsOf s).zipIdx.flatMap fun (arm, i) =>
      (armBinders arm).filterMap fun (field, x) => do
        let e ← scrutinee
        let t ← d.expr prm src fn env (dispatchedExpr e)
        let v ← firstLeaf? arm.kids
        let (_, u) ← d.base.payloadField t v.text field
        let mode ← if (scrutineeThrough? e).isSome then firstCaseRefOf u else some u
        return (binderName x (p ++ [i]), mode)

def bindings (d : SiteTypes) (src : Source) (f : SourceFn) (prm : RowParams) : List (String × MT) :=
  bindingsWith f (d.params src f.name) d.base.field (d.expr prm src f.name) (d.inside prm src f.name)

def exprAt (d : SiteTypes) (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (e : Tree) : Option MT :=
  let tys := d.bindings src f prm
  d.expr prm src f.name ((scopeAt f pos).filterMap fun (n, b) => (tys.lookup b).map (n, ·)) e

end SiteTypes

def siteBindings (src : Source) := (SiteTypes.read src).bindings src

end Kernel
