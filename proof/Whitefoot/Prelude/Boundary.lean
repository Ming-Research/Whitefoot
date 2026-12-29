import Whitefoot.Typing
import Whitefoot.RelRead
import Whitefoot.RelLink
import Whitefoot.StateSource

/-! # PRE-1 at the ordinary callable boundary

Read every parameter in the declaration's own generic scope. The caller
supplies actual types and constants, never names to resolve inside PRE-1.
The relations and their footprints are L7's, including range clauses. -/

namespace Kernel.Prelude

-- spec PRE-1 79e0b60540882cfa
-- spec PRE-1 1634590e4d28f23e
-- spec PRE-1 057a119e9051baa9
def Function.block (f : Function) : Option ContractBlock := do
  let some tree := f.contract | return ⟨[], [], []⟩
  let b ← RelRead.contractBlock tree
  guard (b.defines.length + b.requires.length + b.ensures.length == f.header.clauses.length)
  return b

private def step : String → Option RStep
  | ".len" => some (.measure "len")
  | ".next" => some (.part .next)
  | ".last" => some (.part .last)
  | ".free" => some (.part .free)
  | ".filled" => some (.part .filled)
  | _ => none

private def entries : Nat → List Modules.STok → Option EffRow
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
private def readMeasures (inv : Inventory) (ctx : List Bound) (roots : List (String × Ty))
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
private def contractAt (f : Function) (inv : Inventory) (ctx : List Bound)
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

/-- Read a pure header as the empty row and keep explicit entries in order. -/
def Function.effects (f : Function) : Option EffRow :=
  if f.header.row == [.lit "pure"] then some [] else entries f.header.row.length f.header.row

-- spec PRE-1 c602848334d30c76
-- spec PRE-1 057a119e9051baa9
/-- Convert a well-kinded application into the one callable boundary used
at calls and in function-kind bindings. Result names enter contracts only. -/
def Function.instantiate (f : Function) (inv : Inventory) (ctx : List Bound)
    (types : List Ty) (consts : List CArg) : Option Specialization := do
  let h := f.header
  let sc := f.scope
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
  let row ← f.effects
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

/-- Instantiation retains the written entries, each rooted at a reference
parameter. The types and constants do not change the list of steps. -/
theorem Function.instantiated_effects {f : Function} {inv : Inventory} {ctx : List Bound}
    {types : List Ty} {consts : List CArg} {s : Specialization}
    (built : f.instantiate inv ctx types consts = some s) :
    f.effects = some s.fn.boundary.row ∧
    ∀ e ∈ s.fn.boundary.row, ∃ p ∈ s.fn.boundary.params, p.name = e.root ∧ p.mode ≠ .owned := by
  unfold Function.instantiate at built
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
  let given := if app.fn.name == "shared_close" then closedInvariants σ resultTy else []
  let contract := { app.contract with ensures := app.contract.ensures ++ given }
  return { params := contract.params, contract, resultTy,
           ctx := { params, written, consts, results := [(app.contract.result, resultTy)], supplied := b.supplied,
                    exchange := app.fn.name == "swap" } }

/-- The row of the selected instance for StateSetting.rowWrites. Keep
each terminal measure and window part separate from its base. -/
def Specialization.writes (app : Specialization) : Option (List (String × RowRegion)) :=
  (app.fn.boundary.row.filter (·.cat == .writes)).mapM fun e => do
    let selection ← match e.steps with
      | [] => some SRowSelection.whole
      | [.measure x] => some (.measure x)
      | [.part .next] => some (.window "next")
      | [.part .last] => some (.window "last")
      | [.part .filled] => some (.window "filled")
      | [.part .free] => some (.window "free")
      | _ => none
    return (e.root, { path := [], selection })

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
