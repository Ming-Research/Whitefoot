module

public import Whitefoot.Prelude.Boundary
public import Whitefoot.Prelude.MapRows
public import Whitefoot.Prelude.Storage
public import Whitefoot.Release
public import Whitefoot.Realize

/-! # Supplied PRE-1 definitions on the machine

A resolved instance has an entry and, for an operation with a control
effect, one private continuation. Operands come from the call site. The
entry runs with the bindings the interpreter installed in the callee.
-/

@[expose] public section


namespace Kernel.Prelude

variable {P : Type}

/-- The source point space is disjoint from the build's points, even
when the same generic has several concrete instances. -/
inductive CallPoint (P : Type) where
  | source (pt : P)
  | enter (index : Nat)
  | resume (index : Nat)
  deriving DecidableEq

structure Actual (P : Type) where
  arg : CallArg
  eval : (Held → Row P) → Row P

structure Definition (P : Type) where
  fn : Fn Ty RelClause
  entry : P
  first : ActId → Row P
  after : Option (ActId → Row P) := none
  windowOp : Option WinOp := none
  /-- Retain the contract with its result binder and routing when the
  instance is linked. The erased clause footprints cannot recover them. -/
  selected : Option Specialization := none

def Definition.site (d : Definition P) (xs : List (Actual P)) (starts : Bool) : CallSite :=
  { callee := d.fn.name, args := xs.map (·.arg), starts }

/-- The arguments' values, evaluated in order. -/
def evalActuals : List (Actual P) → (List Held → Row P) → Row P
  | [], k => k []
  | x :: xs, k => x.eval fun h => evalActuals xs fun hs => k (h :: hs)

/-- Whether a call site describes an argument as its parameter receives it. -/
def argFits : PassMode → CallArg → Bool
  | .owned, .byValue .. => true
  | .ref, .ref _ => true
  | .rangeRef, .ref _ => true
  | _, _ => false

/-- The parameters of a supplied function, as `passArgs` takes them. -/
def Definition.modes (d : Definition P) : List (String × PassMode) :=
  d.fn.boundary.params.map fun p => (p.name, p.mode)

-- spec PRE-1 c602848334d30c76
/-- A call of a supplied function: its arguments' values, passed as every
call the table makes passes its own (`passArgs`), then its entry. Each PRE-1
declaration has exactly one result. In a return expression the destination
is the caller's temporary and the resume point returns it. A start takes no
reference [WAIT-3]. -/
def Definition.invoke (d : Definition P) (xs : List (Actual P)) (dest : Place)
    (next : P) (starts : Bool := false) : Row P :=
  let site := d.site xs starts
  if starts && d.modes.any (·.2 != .owned) then .outside "a start passed a reference"
  else if (d.modes.zip xs).all fun (p, x) => argFits p.2 x.arg then
    evalActuals xs fun hs => withPassed d.modes hs fun bound =>
      .finish (if site.starts then .start d.entry bound (some dest) next
               else .call d.entry bound [dest] next)
  else .outside "prelude argument mode"

/-- The window operation an application of a definition runs, with the
parameters that hold its windows, and whether the call names the operation. -/
def Definition.windowEntry (d : Definition P) (direct : Bool) : Option (WinOp × List String × Bool) :=
  d.windowOp.map fun op =>
    (op, d.fn.boundary.params.filterMap fun p =>
      if p.mode == .ref || op == .freeEmpty then some p.name else none, direct)

structure LinkedCode (P : Type) where
  start : P
  source : P → ActId → Row (CallPoint P)
  definitions : List (Definition (CallPoint P))
  /-- Indirect sites are classified at the calling continuation, independently
  of the instance name selected by the function argument. -/
  indirect : P → Bool := fun _ => false

instance : Code (LinkedCode P) (CallPoint P) where
  entry c := .source c.start
  windowEntry c pt resume := do
    let .enter i := pt | none
    let d ← c.definitions[i]?
    let .enter j := d.entry | none
    guard (i == j)
    d.windowEntry <| match resume with
      | .source q => !c.indirect q
      | _ => false
  rowAt c pt a :=
    match pt with
    | .source s => c.source s a
    | .enter i =>
      match c.definitions[i]? with
      | some d => d.first a
      | none => .outside "unknown prelude entry"
    | .resume i =>
      match c.definitions[i]?.bind (·.after) with
      | some row => row a
      | none => .outside "unknown prelude continuation"

/-- The same point table supplies the non-host entries and the ownership
of every internal continuation to L6. -/
def LinkedCode.realization (c : LinkedCode P) (src : Realization Ty P)
    (valuation : Machine (CallPoint P) → Frame (CallPoint P) → Valuation)
    (targets : Machine (CallPoint P) → Frame (CallPoint P) → Nat × String → Option Sel := fun _ _ _ => none) :
    Realization Ty (CallPoint P) where
  site
    | .source pt => src.site pt
    | _ => none
  entry n :=
    match c.definitions.find? (·.fn.name == n) with
    | some d => some d.entry
    | none => (src.entry n).map CallPoint.source
  supplied
    | .source _ => none
    | .enter i => c.definitions[i]?.map (·.fn.name)
    | .resume i => c.definitions[i]?.bind fun d => d.after.map fun _ => d.fn.name
  states := src.states
  val := valuation
  targets := targets
  variantOf t v :=
    match t with
    | .named (.prelude owner) .. => do
      let tag ← v.tag?
      let ctor ← constructors.find? fun c => c.owner == owner && c.tag == tag
      return ctor.variant.name
    | _ => src.variantOf t v
  okTag := Prelude.okTag
  errTag := Prelude.errTag

/-- The binding a supplied function keeps its result in, a name the construct
table gives as it does its other hidden ones: a body of chapter 7 declares it,
so it is none of the names the machine keeps to itself (`machineName`). -/
abbrev resultName := "#prelude"

def resultPlace (a : ActId) := Place.binding a resultName

def ret (v : Owned) : Row P := .finish (.ret [v])

def number (n : Nat) := Owned.int 64 false (Int.ofNat n)

def natArg (h : Held) (k : Nat → Row P) : Row P :=
  match h with
  | .owned (.int 64 false n) =>
    if 0 ≤ n ∧ n.toNat < 2^64 then k n.toNat else .outside "out of range u64"
  | _ => .outside "expected a u64"

/-- An operation result uses the same constructor as a source expression. -/
def variantValue (name : String) (vs : List Owned) : Option Owned := do
  let ctor ← constructor? name
  guard (vs.length == ctor.variant.fields.length)
  return .agg false ctor.tag (Parts.ofList (vs.map some))

def variantResult (name : String) (vs : List Owned) : Row P :=
  match variantValue name vs with
  | some v => ret v
  | none => .outside "unknown prelude result"

-- spec PRE-1 7b31b400442cb178
/-- A supplied function returns the value its operation left in the result.
A close writes a whole `None` there before it ends its handle, and the end of
life replaces it by `Some` of the state (`Held.received`), which can itself be
a `None`. The interpreter discharges end-of-life work first. -/
def takeResult (a : ActId) : Row P :=
  .consume (resultPlace a) fun h =>
    match h with
    | .owned v => ret v
    | _ => .outside "the result is a reference"

/-- Take an argument from its parameter's binding: a consumption of a value
whose type at this instance lacks copy, and a read of a reference or of a
value that copies, since a consumption denotes a copy there. -/
def takeArg (tc : TypeCells Ty) (a : ActId) (p : BoundaryParam Ty) (k : Held → Row P) : Row P :=
  let q := Place.binding a p.name
  if p.mode == .owned && !tc.copy p.type then .consume q k else .read q k

-- spec PRE-1 0bbb3385d9b39366
-- spec PRE-1 93ba87aaa1cc22bf
/-- The binding row and the supplied definition use exactly the same
operation. Only the supplied path needs a private result and a return. -/
def objectDefinition (tc : TypeCells Ty) (fn : Fn Ty RelClause) (p : BoundaryParam Ty) (op : ObjectOp)
    (entry next : P) : Definition P :=
  let first := fun a => takeArg tc a p fun h => op.apply h (resultPlace a) next
  { fn, entry, first, after := some takeResult }

-- spec PRE-1 2b2ce4ebf8db95e4
/-- The observation of a cell and each claim is a single word access.
A losing claim has no new value. The continuation sees the old value
and applies the very transition that performed the update. -/
def decision (cell : Held) (wish : Option Owned) : Row P :=
  match cell with
  | .ref p _ => .read p fun h =>
    match h with
    | .owned (.handle o) =>
      let q : Place := ⟨.word o, []⟩
      let done := fun (x : Held) =>
        match x with
        | .owned v => ret (P := P) v
        | _ => .outside "invalid decision word"
      match wish with
      | none => .read q done
      | some v =>
        let update := fun old =>
          if some old == (variantValue "Open" []).map Held.owned then some (Held.owned v)
          else none
        .claim q update fun old => done ((update old).getD old)
    | _ => .outside "expected a decision cell handle"
  | _ => .outside "expected a decision cell reference"

-- spec PRE-1 0bbb3385d9b39366
/-- Frozen.inner projects the value root belonging to this same handle. -/
def frozenInner (handle : Held) (k : Place → Row P) : Row P :=
  match handle with
  | .owned (.handle o) => k ⟨.frozen o, []⟩
  | _ => .outside "expected a frozen handle"

-- spec PRE-1 af5af84bcb982632
/-- Keep the map allocation at its current place. Only the detached
contents go to the leaving edge, with the map's derived traversal. -/
def clearMap (a : ActId) (map : Held) (walk : Owned → List ObjId) (next : P) : Row P :=
  match map with
  | .ref p _ => .read p fun h =>
    match h with
    | .owned (.agg true 0 ps) =>
      match ps with
      | .full .unit (.full (.int 64 false cap) (.full .unit (.full (.keyed _) (.full (.keyed _) .nil)))) =>
        .write p (.owned (.emptyMap cap.toNat))
          (.write (resultPlace a) (.owned (.agg false 0 ps))
            (.finish (.scopeExit [resultName] [(resultPlace a, walk)] next)))
      | _ => .outside "malformed map contents"
    | _ => .outside "expected a map"
  | _ => .outside "expected a map reference"

def scanResult (within : Bool) : ScanStep → Row P
  | .next c => if within then variantResult "Next" [number c] else ret (number c)
  | .needs n => variantResult "Needs" [number n]

/-- The extent is a mathematical input. No u64 conversion takes place
until the scan has selected whole groups and computed its cursor. -/
def scan (inputs : Inputs) (map cursor keys : Held) (limit : Option Nat)
    (extent : Held) : Row P :=
  match extent with
  | .owned (.int _ false n) =>
    natArg cursor fun c =>
      Row.mapScan inputs.maps map keys c n.toNat limit (scanResult limit.isSome)
  | _ => .outside "expected a scan extent"

/-- The caller has evaluated the arguments. Fetch the installed bindings
in declaration order. Take ownership of value arguments exactly once. -/
def takeArgs (tc : TypeCells Ty) (a : ActId) : List (BoundaryParam Ty) → (List Held → Row P) → Row P
  | [], k => k []
  | p :: ps, k => takeArg tc a p fun h => takeArgs tc a ps fun rest => k (h :: rest)

-- spec PRE-1 943bb8f8e1b9546e
-- spec PRE-1 fbf3ec177c793004
def withReport (inputs : Inputs) (name : String) (args : List Held) (report : Held) :
    Row P :=
  match name, args with
  | "key_set_new", [cap] => natArg cap fun capacity => natArg report fun bytes =>
    ret (KeySet.owned { capacity, bytes })
  | "key_set_bytes", [.ref q _] => Row.readKeySet q fun set => natArg report fun bytes =>
    if bytes == set.bytes then ret (number bytes) else .outside "incorrect byte report"
  | "map_scan", [m, c, _, keys] => scan inputs m c keys none report
  | "map_scan_within", [m, c, _, limit, keys] =>
    natArg limit fun n => scan inputs m c keys (some n) report
  | _, _ => .outside "incorrect input arguments"

/-- A definition whose one row takes the arguments and returns. -/
def once (tc : TypeCells Ty) (fn : Fn Ty RelClause) (entry : P) (row : List Held → Row P) : Definition P :=
  { fn, entry, first := fun a => takeArgs tc a fn.boundary.params row }

/-- A definition that returns `unit` after its row's control. -/
def leaving (fn : Fn Ty RelClause) (entry : P) (row : ActId → Row P) : Definition P :=
  { fn, entry, first := row, after := some fun _ => ret .unit }

/-- The supplied functions of one parameter that work on its object. -/
def supplyObject (tc : TypeCells Ty) (fn : Fn Ty RelClause) (p : BoundaryParam Ty) (entry next : P) :
    Option (Definition P) :=
  let walk := releaseWalk tc p.type
  match objectOp fn.name walk with
  | some op => some (objectDefinition tc fn p op entry next)
  | none =>
    if fn.name == "shared_close" then
      let first := fun a => Row.write (resultPlace a) (.owned (.agg false 0 .nil))
        (.finish (.close (Place.binding a p.name) (resultPlace a) next))
      some { fn, entry, first, after := some takeResult }
    else if fn.name == "release" then
      some (leaving fn entry fun a =>
        let q := Place.binding a p.name
        .finish (.scopeExit [p.name] [(q, walk)] next))
    else if fn.name == "map_clear" then
      some (leaving fn entry fun a => .read (Place.binding a p.name) fun h => clearMap a h walk next)
    else none

/-- The supplied functions that are rows of the window operations. -/
def supplyWindow (tc : TypeCells Ty) (fn : Fn Ty RelClause) (types : List Ty) (row : WindowRow)
    (entry next : P) : Option (Definition P) :=
  let ps := fn.boundary.params
  let tys := ps.map (·.type)
  if row.admits tys == fn.boundary.results.head? && operandTypes fn.name tys == some types then
    if row.consumes then
      match ps with
      | [p] => some { (leaving fn entry fun a => freeEmpty tc p.type a p.name next) with windowOp := some row.op }
      | _ => none
    else
      let first := fun a => takeArgs tc a ps fun args => window tc row tys a args next
      if row.op == .clear then some { (leaving fn entry first) with windowOp := some row.op }
      else some { fn, entry, first, windowOp := some row.op }
  else none

/-- The other supplied functions, each by its name. -/
def supplyNamed (tc : TypeCells Ty) (inputs : Inputs) (fn : Fn Ty RelClause) (entry next : P) :
    Option (Definition P) :=
  match fn.name with
  | "swap" => some (once tc fn entry fun
    | [.ref x _, .ref y _] => .exchange x y (ret .unit)
    | _ => .outside "an exchange needs two references")
  | "decision_cell_new" =>
    (variantValue "Open" []).map fun initial =>
      let walk := releaseWalk tc (Ty.prelude "DecisionState" [])
      let first := fun a => Row.finish (.create .word walk initial (resultPlace a) next)
      { fn, entry, first, after := some takeResult }
  | "decision_cell_read" => some (once tc fn entry fun
    | [h] => decision h none
    | _ => .outside "decision argument count")
  | "claim_written" => (variantValue "Written" []).map fun wish => once tc fn entry fun
    | [h] => decision h (some wish)
    | _ => .outside "decision argument count"
  | "claim_killed" => (variantValue "Killed" []).map fun wish => once tc fn entry fun
    | [h] => decision h (some wish)
    | _ => .outside "decision argument count"
  | "map_new" => some (once tc fn entry fun
    | [cap] => natArg cap fun n => ret (.emptyMap n)
    | _ => .outside "map_new argument count")
  | "map_count" => some (once tc fn entry fun
    | [m] => Row.mapCount m fun n => ret (number n)
    | _ => .outside "map_count argument count")
  | "key_set_insert" => some (once tc fn entry fun
    | [ks, bytes] => Row.keySetInsert inputs.maps ks bytes fun n => ret (number n)
    | _ => .outside "key_set_insert argument count")
  | "key_set_read_key" => some (once tc fn entry fun
    | [ks, i, out] => natArg i fun n => Row.keySetReadKey ks n out fun len => ret (number len)
    | _ => .outside "key_set_read_key argument count")
  | "key_set_new" | "key_set_bytes" | "map_scan" | "map_scan_within" =>
    let first := fun a => Row.finish (.input (resultPlace a) next)
    let after : ActId → Row P := fun a => Row.consume (resultPlace a) fun report =>
      takeArgs tc a fn.boundary.params fun args => withReport inputs fn.name args report
    some { fn, entry, first, after := some after }
  | _ => none

-- spec PRE-1 2e5687a2998c681e
-- spec PRE-1 2b2ce4ebf8db95e4
-- spec PRE-1 60d66e0d4dd85a76
-- spec PRE-1 93ba87aaa1cc22bf
-- spec PRE-1 7b31b400442cb178
-- spec PRE-1 c602848334d30c76
/-- Link the selected PRE-1 function to its machine implementation.
The types read here are the instantiated parameter types. No source body
is manufactured for a supplied definition. -/
def supply (tc : TypeCells Ty) (inputs : Inputs) (fn : Fn Ty RelClause)
    (types : List Ty) (consts : List CArg) (entry next : P) :
    Option (Definition P) :=
  if fn.boundary.supplied && !fn.host && fn.body.isNone && fn.boundary.results.length == 1 then
    let object := match fn.boundary.params with
      | [p] => supplyObject tc fn p entry next
      | _ => none
    match object with
    | some d => some d
    | none =>
      match windowRows.find? (·.op.spelling == fn.name) with
      | some row => supplyWindow tc fn types row entry next
      | none =>
        fn.boundary.results.head?.bind fun result =>
          match construction (P := P) tc fn.name types consts result with
          | some build => some (once tc fn entry build)
          | none => supplyNamed tc inputs fn entry next
  else none

/-- L6 names each selected application separately. Keep arguments such as
the element of paged_page_len that do not occur in the signature. -/
structure Application where
  id : String
  name : String
  types : List Ty
  consts : List CArg := []

/-- Definition builders and the caller's release walks share the
execution's ordering of map entries. -/
def executionCells (inv : Inventory) (inputs : Inputs) : TypeCells Ty :=
  { L3.actualCells inv L3.segmentsLengths with entryOrder := inputs.maps.releases }

/-- Both representations of a linked point select and rename the same
instances. Only the addresses passed to the row builders differ. -/
def linkDefinitions (inv : Inventory) (inputs : Inputs) (instances : List Application)
    (enter resume : Nat → P) : Option (List (Definition P)) := do
  guard (instances.map (·.id)).Nodup
  let tc := executionCells inv inputs
  instances.zipIdx.mapM fun (app, i) => do
    let selected ← specializationOf app.name app.types app.consts inv
    let d ← supply tc inputs selected.fn app.types selected.consts (enter i) (resume i)
    return { d with fn := { d.fn with name := app.id }, selected := some selected }

/-- L6 names concrete instances separately. The resolved instance name
is assigned after dispatch on the PRE-1 identity. A failed resolution or
ambiguous instance name is a link failure, before the machine starts. -/
def LinkedCode.ofInstances (inv : Inventory) (inputs : Inputs) (start : P)
    (instances : List Application)
    (source : List (Definition (CallPoint P)) → P → ActId → Row (CallPoint P))
    (indirect : P → Bool := fun _ => false) : Option (LinkedCode P) := do
  let definitions ← linkDefinitions inv inputs instances (CallPoint.enter (P := P)) CallPoint.resume
  return { start, source := source definitions, definitions, indirect }

end Kernel.Prelude
