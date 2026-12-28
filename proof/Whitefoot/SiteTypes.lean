import Whitefoot.SecondCaseState
import Whitefoot.TypeArguments
import Whitefoot.ReadRecords.Items
import Whitefoot.DeclaredInvariants

/-!
# Declarations at sites of a single source

The site reader receives the declaration nodes of one bundle record. Put
each back in its item for the record reader. Keep that tree beside the view:
the view supplies typed signatures and identities, the tree the invariant
bodies. Visibility outside this module is immaterial to this reading.
-/

namespace Kernel

/-- A full array whose length is stored in the value alone. -/
def runtimeArray (e : Ty) : Ty := Ty.prelude "Array" [e]

def boxedArray (e : Ty) : Ty := Ty.prelude "Box" [runtimeArray e]

/-- Both forms of Array select their elements from the same slots. -/
def siteElement? : MT → Option Ty
  | .owned (.named (.prelude "Array") [e] [] _) => some e
  | t => (arrayOf? t).map Prod.fst

/-- An array subscript or a subscript relative to a run. -/
def siteSubscript? (t : MT) : Option Ty :=
  (siteElement? t).orElse fun _ => runOf? t

/-- A slice preserves the run kind of its base, including a paged run. -/
def siteSlice? (t : MT) : Option MT :=
  (siteSubscript? t).map fun e => .owned (.run (isPagedRun t) e)

def siteLength (t : MT) (v : Owned) : Option Nat :=
  if (siteElement? t).isSome then v.arraySlots.map (·.length) else lengthOf? t v

/-- Use the prelude's boxed full-array layout in the machine and symbolic rows. -/
def siteOperation (row : String) (ts : List String) (vs : List Owned) : Except String Owned :=
  match row, ts, vs with
  | "box_array_filled", [_], [count, value] =>
    match u64Of? count with
    | some n => .ok (rebox (Prelude.arrayFilled n value))
    | none => .error "expected a u64 array count"
  | _, _, _ => secondCaseParams.operation row ts vs

structure SiteSignature where
  params : List (String × MT)
  results : List (String × MT)
  supplied : Bool

structure SiteTypes where
  inv : Inventory
  table : Option InvariantTable
  signatures : List (String × SiteSignature)

namespace SiteTypes

private def file : Modules.FileId := ([], "source.wf")

-- Only declaration lookup and elaboration are asked of this bundle. Neither
-- uses the module heap walk or the inventory of operation spellings.
private def modules : Modules.Params where
  ownStorageOnHeap _ := false
  partStep _ := []

private def typing : L3Params := { opNames := [] }

/-- The small signature reader handles one array dimension. Use the
declaration reader for nested arrays and boxes in signatures. Local
box constructions need only the prelude inventory. -/
private def needsArraySignature (src : Source) : Bool :=
  let needs := fun (p : Tree) =>
    let ts := p.tokens
    (ts.filter (·.text == "Array")).length > 1 || ts.any (·.text == "Box")
  src.decls.any fun decl => decl.kids.any fun pl =>
    if pl.prod == "result_binding" then needs pl
    else pl.prod == "param_list" && pl.kids.any fun p => p.prod == "param" && needs p

def read (src : Source) : SiteTypes :=
  if src.structs.isEmpty && src.enums.isEmpty && !needsArraySignature src then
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
          -- This single-record bundle has no module graph for std. Use the
          -- same host type as the exit_status declaration in siteStateParams.
          let mode := fun (x : Modules.Param) =>
            let t := match x.ty with
              | [.name ⟨.std, ["process", "ExitStatus"]⟩ 0] =>
                if x.kind == "&" then MT.ref (.one exitStatusTy) else MT.owned exitStatusTy
              | _ => paramMT sc x
            (x.name, t)
          let sig : SiteSignature :=
            { params := d.header.params.map mode, results := d.header.results.map mode, supplied := !d.body }
          some (d.name, sig)
      | _ => none
    { inv, table, signatures }

/-- Only the type cells, fields, slots and value judgment are taken from
this input. Row effects and carried clauses are supplied by the site. -/
def cellsOf (d : SiteTypes) : ChapterInput where
  inv := d.inv
  order := {}
  consts := secondCaseRelSetting.constant
  rowPaths := secondCaseStateSetting.rowPaths
  rowWrites := secondCaseStateSetting.rowWrites
  rowOp := secondCaseStateSetting.rowOp
  rowStored := secondCaseStateSetting.rowStored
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
    element := fun t => (siteSubscript? t).map MT.owned
    slot := fun t v z => (siteLength t v).bind fun n => if 0 ≤ z ∧ z.toNat < n then some z.toNat else none
    hasMeasure := fun t m => m == "len" && ((siteElement? t).isSome || (runOf? t).isSome)
    measure := fun t m v => if m == "len" then (siteLength t v).map Int.ofNat else none
    field := I.field
    payloadField := I.payloadField
    variants := I.variants
    referent := I.relSetting.referent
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
      (typeInvariantFailure σ { binder := some (item.binder, u) } items item).isSome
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

/-- A construction without type arguments names the same declaration as
a parameter or a field. Do not infer an instance of a generic struct. -/
def structType (d : SiteTypes) (src : Source) (name : String) : Option Ty := do
  guard (src.structs.lookup name).isSome
  let id := DeclId.program bundleModule name
  let decl ← d.inv.find? id
  guard (decl.tparams.isEmpty && decl.cparams == 0 && decl.fparams == 0)
  return .named id [] [] []

/-- The type argument of array_filled, retaining the tokens of a nested
array. Each array consumes at least one token. -/
def elementTy (d : SiteTypes) (src : Source) (ts : List String) : Option Ty :=
  readAt ts.length ts
where
  readAt : Nat → List String → Option Ty
    | 0, _ => none
    | _ + 1, [n] => (d.structType src n).orElse fun _ => secondCaseTyOf src [n]
    | fuel + 1, "Array" :: "<" :: rest =>
      match rest.reverse with
      | ">" :: n :: "," :: e => do
        let t ← readAt fuel e.reverse
        let k ← (arrayCount n).val
        return arrayTy t k
      | _ => none
    | _, _ => none

/-- In expression typing the value of a length is a word. Its place
remains a measure in the state and in the access judgment. -/
def memberType (d : SiteTypes) (t : MT) (x : String) : Option (Nat × MT) :=
  if d.base.hasMeasure t x then some (Layout.len, .owned (.int 64 false))
  else d.base.field t x

def expr (d : SiteTypes) (prm : RowParams) (src : Source) (env : List (String × MT)) (e : Tree) : Option MT :=
  (exprTyWith siteSubscript? prm src d.memberType (fun g => (d.result src g).map Prod.snd) env e).orElse fun _ => do
    let [.node "call" ck] := e.kids | none
    let call := Tree.node "call" ck
    match resolveCall prm src call with
    | .construction _ _ =>
      let [name] := src.expand (callPath call) | none
      (d.structType src name).map MT.owned
    | .operation "box_array_filled" =>
      let [t] := callTargs ck | none
      (d.elementTy src [t]).map fun u => .owned (boxedArray u)
    | .operation "array_filled" =>
      let ta ← ck.find? (·.prod == "targs")
      let [t, n] := ta.kids.filter (·.prod == "targ") | none
      let u ← d.elementTy src (t.tokens.map (·.text))
      let [count] := n.tokens | none
      let k ← (arrayCount count.text).val
      return .owned (arrayTy u k)
    | _ => none

def bindings (d : SiteTypes) (src : Source) (f : SourceFn) (prm : RowParams) : List (String × MT) :=
  bindingsWith siteSubscript? f (d.params src f.name) d.memberType (d.expr prm src)

def exprAt (d : SiteTypes) (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (e : Tree) : Option MT :=
  let tys := d.bindings src f prm
  d.expr prm src ((scopeAt f pos).filterMap fun (n, b) => (tys.lookup b).map (n, ·)) e

end SiteTypes

def siteBindings (src : Source) := (SiteTypes.read src).bindings src

end Kernel
