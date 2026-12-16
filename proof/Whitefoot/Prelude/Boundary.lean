import Whitefoot.Typing
import Whitefoot.RelRead
import Whitefoot.RelLink

/-! # PRE-1 at the ordinary callable boundary

Read every parameter in the declaration's own generic scope. The caller
supplies actual types and constants, never names to resolve inside PRE-1.
The relations and their footprints are L7's, including range clauses. -/

namespace Kernel.Prelude

-- spec PRE-1 79e0b60540882cfa
-- spec PRE-1 1634590e4d28f23e
-- spec PRE-1 dfa8e430f6f7b5b3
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
        return ⟨cat, root, [← step field]⟩ :: (← entries fuel tail)
      else return ⟨cat, root, []⟩ :: (← entries fuel rest)
    | _ => return ⟨cat, root, []⟩ :: (← entries fuel rest)
  | _, _ => none

def Function.scope (f : Function) : NameScope :=
  NameScope.of { ownStorageOnHeap := fun _ => false, partStep := fun _ => [] }
    { opNames := [] } default default default
    { kind := .func, name := f.name, header := f.header, site := default }

-- spec PRE-1 c602848334d30c76
-- spec PRE-1 dfa8e430f6f7b5b3
/-- Convert a well-kinded application into the one callable boundary used
at calls and in function-kind bindings. Result names enter contracts only. -/
def Function.instantiate (f : Function) (inv : Inventory) (ctx : List Bound)
    (types : List Ty) (consts : List CArg) : Option (Fn Ty RelClause) := do
  let h := f.header
  let sc := f.scope
  let ps := expandParams sc h.generics
  let xs := types.map XArg.ty ++ consts.map XArg.c
  guard (kindsAgree ps xs)
  for (p, x) in ps.zip xs do
    if let (.ty _ b, .ty t) := (p, x) then guard (b.admits inv ctx t)
  let read := fun (p : Modules.Param) => do
    let t ← (elabTy sc none default p.ty).toOption
    return t.subst types consts
  let params ← h.params.mapM fun p => do
    let t ← read p
    let mode := if p.kind == "&" then
        match t with
        | .run .. => PassMode.rangeRef
        | _ => .ref
      else .owned
    return ({ name := p.name, mode, type := t } : Param Ty)
  let results ← h.results.mapM read
  let row ← if h.row == [.lit "pure"] then some [] else entries h.row.length h.row
  guard (row.all fun e => params.any fun p => p.name == e.root && p.mode != .owned)
  let block ← f.block
  let closed := ((params.filter (·.mode == .owned)).map (·.name)) ++
    ((h.generics.filter (·.kind == "const")).map (·.name))
  let boundary : Boundary Ty RelClause :=
    { params, results, row, waits := h.waits, supplied := true,
      requires := block.requires.map (RelClause.ofRequires block closed),
      ensures := block.ensures.map (RelClause.ofEnsures block closed (h.results.map (·.name))) }
  return { name := f.name, boundary, body := none }

def instanceOf (name : String) (types : List Ty) (consts : List CArg := [])
    (inv : Inventory := Inventory.of []) (ctx : List Bound := []) : Option (Fn Ty RelClause) :=
  (function? name).bind fun f => f.instantiate inv ctx types consts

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
