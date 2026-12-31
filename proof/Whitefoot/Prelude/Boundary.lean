module

public import Whitefoot.Chapter6
public import Whitefoot.ReadRecords.Items
public import Whitefoot.ReadRecords.InstanceNames
public import Whitefoot.Typing
public import Whitefoot.RelRead
public import Whitefoot.RelLink
public import Whitefoot.StateSource

/-! # PRE-1 at the ordinary callable boundary

Read every parameter in the declaration's own generic scope. The caller
supplies actual types and constants, never names to resolve inside PRE-1.
The relations and their footprints are L7's, including range clauses. -/

@[expose] public section


namespace Kernel.Prelude

-- spec PRE-1 79e0b60540882cfa
-- spec PRE-1 1634590e4d28f23e
-- spec PRE-1 057a119e9051baa9
def Function.block (f : Function) : Option ContractBlock := do
  let some tree := f.contract | do
    guard f.header.clauses.isEmpty
    return ⟨[], [], []⟩
  let b ← RelRead.contractBlock tree
  guard (b.defines.length + b.requires.length + b.ensures.length == f.header.clauses.length)
  return b

def step : String → Option RStep
  | ".len" => some (.measure "len")
  | ".next" => some (.part .next)
  | ".last" => some (.part .last)
  | ".free" => some (.part .free)
  | ".filled" => some (.part .filled)
  | _ => none

def entries : Nat → List Modules.STok → Option EffRow
  | _, [] => some []
  | fuel + 1, .lit mode :: .binder root :: rest => do
    let cat ← match mode with
      | "reads" => some Cat.reads
      | "writes" => some Cat.writes
      | _ => none
    match rest with
    | .lit field :: tail =>
      if field.startsWith "." then
        return { cat, root, steps := [← step field] } :: (← entries fuel tail)
      else return { cat, root, steps := [] } :: (← entries fuel rest)
    | _ => return { cat, root, steps := [] } :: (← entries fuel rest)
  | _, _ => none

/-- The two views of one application. L6 reads the effect row and
contract footprint. REL-6 and CALL-6 also need the result binder. -/
structure Specialization where
  fn : Fn Ty RelClause
  contract : Contract
  consts : List CArg

/-- Resolve the last step of each read after substituting the types.
L6 records reference mode separately, so the type at a parameter is
already the referent. A segment subscript selects a run [OP-4]. -/
def readMeasures (inv : Inventory) (ctx : List Bound) (roots : List (String × Ty))
    (s : Stated) : Stated :=
  let σ : RelSetting :=
    { factSetting inv ctx Layouts.machine with
      referent := some
      field := fun t x => if x == "inner" then (boxContent t).map (0, ·) else none
      element := fun t =>
        if (rowOf inv t).subscript.contains .segmentOffset then
          (elementType inv t).map (.run false ·)
        else elementType inv t
      hasMeasure := fun t m => (measureNamed inv t m).isSome }
  s.measures σ (fun x => roots.lookup x)

/-- Keep an enclosing symbolic const argument as its own closed root.
At a concrete instance CONST-1 folds the expression before substitution. -/
def constTerm (a : CArg) : Term :=
  match a with
  | .lit n => .lit 64 false (Int.ofNat n)
  | _ => .name ("%const " ++ a.text)

/-- OP-14 makes the length in the record a read of the box content
when the window is boxed. The argument itself still passes by value. -/
def contractAt (f : Function) (inv : Inventory) (ctx : List Bound)
    (params : List (BoundaryParam Ty)) (result : String × Ty) (consts : List CArg) :
    Option ContractBlock := do
  let b ← f.block
  let roots := result :: params.map fun p => (p.name, p.type)
  let args := (constBinders f.header.generics).zip (consts.map constTerm)
  let subst := match params with
    | [p] => if f.name == "free_empty" && (boxContent p.type).isSome then
        (p.name, Term.field (.name p.name) "inner") :: args else args
    | _ => args
  let clause := fun (s : Stated) => readMeasures inv ctx roots ((s.expand b.defines).substMany subst)
  return { defines := [], requires := b.requires.map clause,
           ensures := b.ensures.map fun e => { e with body := clause e.body } }

/-- The row is independent of the application's type substitution. -/
def Function.effectRow (f : Function) : Option EffRow :=
  let h := f.header
  if h.row == [.lit "pure"] then some [] else entries h.row.length h.row

-- spec PRE-1 c602848334d30c76
-- spec PRE-1 057a119e9051baa9
/-- Convert a well-kinded application into the one callable boundary used
at calls and in function-kind bindings. Result names enter contracts only. -/
def Function.instantiateIn (f : Function) (sc : NameScope) (inv : Inventory) (ctx : List Bound)
    (types : List Ty) (consts : List CArg) : Option Specialization := do
  let h := f.header
  let ps := expandParams sc h.generics
  let consts := consts.map (CArg.subst [])
  let xs := types.map XArg.ty ++ consts.map XArg.c
  guard (kindsAgree ps xs)
  guard (f.windowFault types default).isNone
  for (p, x) in ps.zip xs do
    if let (.ty _ b, .ty t) := (p, x) then guard (b.admits inv ctx t)
  let read := fun (p : Modules.Param) => do
    let t ← (elabTy sc none default p.ty).toOption
    return t.subst types consts []
  let params ← h.params.mapM fun p => do
    let t ← read p
    let mode := if p.kind == "&" then
        match t with
        | .run .. => PassMode.rangeRef
        | _ => .ref
      else .owned
    return ({ name := p.name, mode, type := t } : BoundaryParam Ty)
  let [result] := h.results | none
  let ty ← read result
  let row ← f.effectRow
  guard (row.all fun e => params.any fun p => p.name == e.root && p.mode != .owned)
  let block ← contractAt f inv ctx params (result.name, ty) consts
  let closed := ((params.filter (·.mode == .owned)).map (·.name)) ++
    (consts.flatMap fun a => (constTerm a).names)
  let boundary : Boundary Ty RelClause :=
    { params, results := [ty], row, waits := h.waits, supplied := true,
      requires := block.requires.map (RelClause.ofRequires block closed),
      ensures := block.ensures.map (RelClause.ofEnsures block closed [result.name]) }
  return { fn := { name := f.name, boundary, body := none }, consts,
           contract := block.contract (params.map (·.name)) result.name }

def Function.instantiate (f : Function) (inv : Inventory) (ctx : List Bound)
    (types : List Ty) (consts : List CArg) : Option Specialization :=
  f.instantiateIn f.scope inv ctx types consts

/-- The instance name keys symbolic calls. The function name remains the
one that labels the event in the host history. -/
structure HostInstance extends Specialization where
  id : String

/-- L13 selects the host function and its arguments. Recover the contract
only from an item whose recorded declaration agrees with that selection. -/
def hostDeclaration (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (m : Modules.ModId) (name : String) (types : List Ty := []) (consts : List CArg := [])
    (interfaceTree : Option Tree := none) : Option HostInstance := do
  guard (m.pkg == p.stdRoot && p.isRegistered m)
  let [d] := (p.view m.interfaceFile).decls.filter (fun d => d.name == name && d.kind == .func) | none
  guard (d.isPublic && !d.body && !d.header.row.isEmpty)
  let contract ← if d.header.clauses.isEmpty then some none else do
    let tree ← interfaceTree
    let [item] := tree.kids.filter (fun i => (ReadRecords.readItem m.interfaceFile i).1 == .decl d) | none
    let node ← item.kids.find? (·.prod == "fn_decl")
    let block ← node.kids.find? (·.prod == "contract_block")
    pure (some block)
  let f : Function := { name := "::".intercalate ("std" :: m.path ++ [name]),
                        header := d.header, contract, rangeNames := [] }
  let sc := NameScope.of pr l3 p m m.interfaceFile d
  let app ← f.instantiateIn sc (Inventory.ofProgram pr l3 p) [] types consts
  let args := types.map (Ty.toTyRef 0) ++ app.consts.map (CArg.toTyRef 0)
  let id := if args.isEmpty then f.name else
    ReadRecords.instanceName { fn := .decl m name, tys := args }
  return { app with id, fn := { app.fn with host := true } }

/-- Instantiation retains the written entries, each rooted at a reference
parameter. The types and constants do not change the list of steps. -/
theorem Function.instantiated_effects {f : Function} {inv : Inventory} {ctx : List Bound}
    {types : List Ty} {consts : List CArg} {s : Specialization}
    (built : f.instantiate inv ctx types consts = some s) :
    f.effectRow = some s.fn.boundary.row ∧
    ∀ e ∈ s.fn.boundary.row, ∃ p ∈ s.fn.boundary.params, p.name = e.root ∧ p.mode ≠ .owned := by
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨ps, _, built⟩ := Option.bind_eq_some_iff.mp built
  split at built <;> try contradiction
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨row, written, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, checked, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  cases Option.some.inj built
  refine ⟨written, ?_⟩
  have ok : (row.all fun e => ps.any fun p => p.name == e.root && p.mode != .owned) = true := by
    apply Classical.byContradiction
    intro bad
    simp [guard, bad] at checked
  intro e he
  obtain ⟨p, hp, good⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok e he)
  exact ⟨p, hp, by simpa using good⟩

def specializationOf (name : String) (types : List Ty) (consts : List CArg := [])
    (inv : Inventory := Inventory.of []) (ctx : List Bound := []) : Option Specialization :=
  (function? name).bind fun f => f.instantiate inv ctx types consts

def instanceOf (name : String) (types : List Ty) (consts : List CArg := [])
    (inv : Inventory := Inventory.of []) (ctx : List Bound := []) : Option (Fn Ty RelClause) :=
  (specializationOf name types consts inv ctx).map (·.fn)

-- spec STATE-2 907d69cfad4944e1
/-- What a close of a shared object gives where the call hands back its
result, of the type `resultTy`: each invariant the type of the object's state
carries, over the state the result holds, under the route that it holds
`Some`. They are premises of the call's continuation as declared
postconditions are (`PostconditionsAtReturn`), since the build supplies the
close. An atomic statement's entry has the same premise of the same state. -/
def closedInvariants (σ : StateSetting) (resultTy : σ.Ty) : List Ensures :=
  match σ.payloadField resultTy "Some" "value" with
  | none => []
  | some (_, state) =>
    let held := "closed state"
    (σ.carries state).map fun c =>
      { route := some { result := none, variant := "Some", binds := [{ field := "value", bound := held }] },
        body := (σ.carriedClause c).2.substMany [((σ.carriedClause c).1, Term.name held)] }

/-- The common part of the state declaration, also used after the linker
has projected the row and replaced the function name by an instance id. -/
def declaredAt (σ : StateSetting) (contract : Contract) (name : String) (supplied : Bool)
    (params : List (String × σ.Ty)) (resultTy : σ.Ty) (written consts : List String) : DeclaredFn σ :=
  let given := if name == "shared_close" then closedInvariants σ resultTy else []
  { params := contract.params, contract := { contract with ensures := contract.ensures ++ given }, resultTy,
    ctx := { params, written, consts, results := [(contract.result, resultTy)], supplied,
             exchange := name == "swap" } }

/-- The declaration for L8's call transfer. Reconstruct reference kinds
from L6's separate modes before mapping the types into the setting. A close
of a shared object also gives what its state carries (`closedInvariants`). -/
def Specialization.declared (app : Specialization) (σ : StateSetting)
    (ty : MT → Option σ.Ty) : Option (DeclaredFn σ) := do
  let b := app.fn.boundary
  let params ← b.params.mapM fun p => do
    let mt := if p.mode == .owned then MT.owned p.type else .ref (RefKind.ofReferent p.type)
    return (p.name, ← ty mt)
  let [result] := b.results | none
  let resultTy ← ty (.owned result)
  let written := b.refParams.filter fun x => b.row.any fun e => e.cat == .writes && e.root == x
  let consts := app.consts.flatMap fun a => (constTerm a).names
  return declaredAt σ app.contract app.fn.name b.supplied params resultTy written consts

def projectedEntry (e : Entry) : Option (Bool × String × RowRegion) := do
    let selection ← match e.steps with
      | [] => some SRowSelection.whole
      | [.measure x] => some (.measure x)
      | [.part .next] => some (.window "next")
      | [.part .last] => some (.window "last")
      | [.part .filled] => some (.window "filled")
      | [.part .free] => some (.window "free")
      | _ => none
    return (e.cat == .writes, e.root, { path := [], selection })

/-- Project a supplied declaration in written order. The site uses both
categories, the state transfer just the writes. A selector we cannot read
leaves the entire requested projection unresolved. -/
def projectedRow (row : EffRow) : Option (List (Bool × String × RowRegion)) :=
  row.mapM projectedEntry

/-- In a projected library declaration, a group cannot supply an indexed
or ranged continuation. This concerns the declaration before substitution,
so it places no restriction on the path of an actual operand. -/
theorem projectedRow_short {row : EffRow} {out : List (Bool × String × RowRegion)}
    (ok : projectedRow row = some out) {e : Entry} (mem : e ∈ row) : e.steps.length ≤ 1 := by
  unfold projectedRow at ok
  induction row generalizing out with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases hx : projectedEntry x with
    | none => rw [hx] at ok; cases ok
    | some v =>
      rcases List.mem_cons.mp mem with eq | tail
      · subst x
        cases steps : e.steps with
        | nil => decide
        | cons a rest =>
          cases rest with
          | nil => simp
          | cons b more =>
            unfold projectedEntry at hx
            rw [steps] at hx
            cases a
            case part p => cases p <;> contradiction
            all_goals contradiction
      · cases hs : xs.mapM projectedEntry with
        | none => rw [hx, hs] at ok; cases ok
        | some ys => exact ih hs tail

def regionsOf (row : EffRow) (keep : Cat → Bool) : Option (List (String × RowRegion)) :=
  (projectedRow (row.filter fun e => keep e.cat)).map (·.map Prod.snd)

def Specialization.writes (app : Specialization) : Option (List (String × RowRegion)) :=
  regionsOf app.fn.boundary.row (· == .writes)

/-- Apply the direct header only after OP-10 has fixed the window and
element types. The ordinary FN-2 header also serves function actuals. -/
def direct (name : String) (operands types : List Ty) (consts : List CArg := [])
    (inv : Inventory := Inventory.of []) (ctx : List Bound := []) : Option (Fn Ty RelClause) := do
  let ts ← if implicitHeader name then do
      guard (types.isEmpty && consts.isEmpty)
      if let some row := windowRows.find? (·.op.spelling == name) then
        guard (row.admits operands).isSome
      operandTypes name operands
    else some types
  let fn ← instanceOf name ts consts inv ctx
  guard (fn.boundary.params.map (·.type) == operands)
  return fn

/-- The callee class of a resolved object operation. L2 evaluates its
argument directly. The supplied entry evaluates it from its activation. -/
def objectOp (name : String) (walk : Owned → List ObjId) : Option ObjectOp := do
  let f ← function? name
  match f.name with
  | "shared_new" => return .create .shared walk
  | "frozen_new" => return .create .frozen walk
  | "shared_share" | "shared_read" | "shared_read_share" | "frozen_share"
  | "decision_cell_share" => return .share
  | _ => none

/-- Resolving an object constructor preserves the caller's release walk. -/
theorem objectOp_create {name : String} {walk w : Owned → List ObjId} {k : ObjKind}
    (h : objectOp name walk = some (.create k w)) : w = walk := by
  cases hf : function? name with
  | none => simp [objectOp, hf] at h
  | some f =>
    simp [objectOp, hf] at h
    split at h <;> cases h <;> rfl

end Kernel.Prelude
